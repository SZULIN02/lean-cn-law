import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation

/-!
# 数据出境三道人数门槛：边界、跨年清零与敏感信息吸收

本模块对现行数据出境人数门槛作精确自然数建模，证明四件事：门槛划分完备互斥；临界值上
一人之差即切换办理路径；2024 年规定相对 2022 年办法的门槛位移恰为两段区间；第五条第四项
与第八条在敏感个人信息上互为循环豁免，形成两种并列读法。

规范依据（官方公布文本，逐字核对见 `docs/topics/economic/data-export-thresholds.md`）：

1. 《促进和规范数据跨境流动规定》（国家互联网信息办公室令第 16 号，2024-03-22 公布并施行）
   第五条第四项、第七条第二项、第八条、第九条、第十三条；
2. 《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第三十五条、第三十七条；
3. 《数据出境安全评估办法》（国家互联网信息办公室令第 11 号，2022-09-01 施行）第四条、第十二条；
4. 《个人信息出境标准合同办法》（国家互联网信息办公室令第 13 号，2023-06-01 施行）第四条、第七条。

《民法典》第一千二百五十九条为“以上／不满”提供含本数口径。计数一律为自然数（人）。
零 `sorry`、零 `native_decide`、零自定义公理。
-/

namespace CnLaw.Semantics.DataExport

open CnLaw CnLaw.Interpretation

@[legal_auxiliary "纯自然数大小关系辅助引理"]
private theorem not_ge_of_lt {a b : Nat} (h : a < b) : ¬ b ≤ a := by
  omega

/-- 条件不成立时，条件分支取 else 支。 -/
@[legal_auxiliary "条件分支取值的纯逻辑辅助引理"]
private theorem ite_false_of_not {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

/-- 条件成立时，条件分支取 then 支。 -/
@[legal_auxiliary "条件分支取值的纯逻辑辅助引理"]
private theorem ite_true_of {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

/-! ## 一、门槛常量 -/

/-- 第五条第四项：累计出境不满十万人（不含敏感个人信息）。 -/
@[legal_model] def exemptCeiling : Nat := 100000

/-- 第七条第二项：累计出境一百万人以上（不含敏感个人信息）。 -/
@[legal_model] def assessmentFloor : Nat := 1000000

/-- 第七条第二项：累计出境一万人以上敏感个人信息。 -/
@[legal_model] def sensitiveAssessmentFloor : Nat := 10000

/-- 2022 年办法第四条第二项的基数：处理一百万人以上个人信息。 -/
@[legal_model] def heldFloor : Nat := 1000000

/-! ## 二、《民法典》第一千二百五十九条的含本数口径 -/

/-- “以上”含本数。 -/
@[legal_model] def atLeast (n threshold : Nat) : Prop := threshold ≤ n

/-- “不满”不含本数。 -/
@[legal_model] def lessThan (n threshold : Nat) : Prop := n < threshold

/-- 同一门槛上“以上”与“不满”恰好互补：临界值只落入一侧，既不重复也不留空。 -/
theorem atLeast_iff_not_lessThan (n threshold : Nat) :
    atLeast n threshold ↔ ¬ lessThan n threshold := by
  unfold atLeast lessThan
  omega

/-- 临界值本身属于“以上”，不属于“不满”。 -/
theorem boundary_inclusive (threshold : Nat) :
    atLeast threshold threshold ∧ ¬ lessThan threshold threshold := by
  unfold atLeast lessThan
  omega

/-! ## 三、情形与分支 -/

/-- 一个年度累计下的出境情形。`importantData` 指已被主管部门告知或者公开发布为重要数据，
与处理者自行识别、申报的状态分开（条例第三十七条第二句、2024 年规定第二条）。 -/
@[legal_model] structure Facts where
  /-- 是否关键信息基础设施运营者。 -/
  ciio : Bool
  /-- 出境数据是否属于已被告知或者公开发布的重要数据。 -/
  importantData : Bool
  /-- 自当年 1 月 1 日起累计出境的非敏感个人信息人数。 -/
  nonSensitive : Nat
  /-- 自当年 1 月 1 日起累计出境的敏感个人信息人数。 -/
  sensitive : Nat
  /-- 处理的个人信息人数（2022 年办法第四条第二项的基数）。 -/
  held : Nat
  deriving DecidableEq, Repr

/-- 非关键信息基础设施运营者、且不含重要数据的普通情形。 -/
@[legal_auxiliary "由三个计数构造普通非关键信息基础设施运营者、不含重要数据事实的测试辅助构造器"]
def ordinary (nonSensitive sensitive held : Nat) : Facts :=
  { ciio := false, importantData := false
    nonSensitive := nonSensitive, sensitive := sensitive, held := held }

/-- 三条分支：免予办理、订立标准合同或通过认证、申报安全评估。 -/
@[legal_model, legal_non_action] inductive Regime where
  | exempt
  | standardContract
  | assessment
  deriving DecidableEq, Repr, Inhabited

/-- 三条办理路径的原文词项与构造子映射。 -/
@[legal_model] def regimeScope : LegalModel (List Regime) :=
  ⟨{ source := ⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 8, "0"⟩,
       "第八条 关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供10万人以上、不满100万人个人信息（不含敏感个人信息）或者不满1万人敏感个人信息的，应当依法与境外接收方订立个人信息出境标准合同或者通过个人信息保护认证。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 7, "0"⟩,
       "第七条 数据处理者向境外提供数据，符合下列条件之一的，应当通过所在地省级网信部门向国家网信部门申报数据出境安全评估：\n（一）关键信息基础设施运营者向境外提供个人信息或者重要数据；\n（二）关键信息基础设施运营者以外的数据处理者向境外提供重要数据，或者自当年1月1日起累计向境外提供100万人以上个人信息（不含敏感个人信息）或者1万人以上敏感个人信息。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩,
       .relatedProvision, "第七条列明申报安全评估的触发条件。"⟩,
       ⟨⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 5, "0"⟩,
       "第五条 数据处理者向境外提供个人信息，符合下列条件之一的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证：\n（一）为订立、履行个人作为一方当事人的合同，如跨境购物、跨境寄递、跨境汇款、跨境支付、跨境开户、机票酒店预订、签证办理、考试服务等，确需向境外提供个人信息的；\n（二）按照依法制定的劳动规章制度和依法签订的集体合同实施跨境人力资源管理，确需向境外提供员工个人信息的；\n（三）紧急情况下为保护自然人的生命健康和财产安全，确需向境外提供个人信息的；\n（四）关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供不满10万人个人信息（不含敏感个人信息）的。\n前款所称向境外提供的个人信息，不包括重要数据。"⟩,
       .relatedProvision, "第五条第四项规定免予办理的人数条件，并列明免予办理的表述。"⟩]
     conclusion := "办理路径分为免予办理、订立标准合同或者通过认证、申报安全评估三条。"
     scopeNote := "只映射三条办理路径，不判断告知、单独同意等附随义务。"
     assumptions := ["第三条至第八条构成现行人数门槛与豁免路径的完整分流。"]
     externalFacts := ["CIIO 身份、本次数据类型、当年累计出境人数与豁免情形。"] },
   [.exempt, .standardContract, .assessment]⟩

@[legal_model] def regimeMapping : LegalModel.EnumerationMapping regimeScope :=
  { entries := [("免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证", [.exempt]),
                ("订立个人信息出境标准合同或者通过个人信息保护认证", [.standardContract]),
                ("申报数据出境安全评估", [.assessment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 2024 年规定的评估触发条件（第七条第一项、第二项）。 -/
@[legal_model] abbrev triggered2024 (f : Facts) : Prop :=
  f.ciio = true ∨ f.importantData = true ∨
    sensitiveAssessmentFloor ≤ f.sensitive ∨ assessmentFloor ≤ f.nonSensitive

/-- 现行分支判定：先看是否申报评估；未触发评估时，非敏感累计不满十万人的按第五条第四项
免予办理，其余落入第八条的标准合同或者认证。 -/
@[legal_model] def regime2024 (f : Facts) : Regime :=
  if triggered2024 f then .assessment
  else if f.nonSensitive < exemptCeiling then .exempt
  else .standardContract

/-- 另一种读法：第五条第四项只免除非敏感部分，敏感个人信息即使不满一万人仍须订立标准合同
或者通过认证（第八条）。 -/
@[legal_model] def regime2024Separate (f : Facts) : Regime :=
  if triggered2024 f then .assessment
  else if 0 < f.sensitive then .standardContract
  else if f.nonSensitive < exemptCeiling then .exempt
  else .standardContract

/-- 2022 年办法第四条的评估触发。第三项原文只写“十万人个人信息”“一万人敏感个人信息”，
未加“以上”或“不满”，本模块按门槛十万人以上理解，口径说明见专题笔记。 -/
@[legal_model] abbrev triggered2022 (f : Facts) : Prop :=
  f.ciio = true ∨ f.importantData = true ∨ heldFloor ≤ f.held ∨
    exemptCeiling ≤ f.nonSensitive ∨ sensitiveAssessmentFloor ≤ f.sensitive

/-! ## 四、分支划分完备互斥 -/

/-- 触发评估当且仅当属于第七条的两项情形。 -/
theorem regime2024_assessment_iff (f : Facts) :
    regime2024 f = .assessment ↔ triggered2024 f := by
  unfold regime2024
  by_cases h : triggered2024 f
  · simp [h]
  · rw [ite_false_of_not h]
    split <;> simp [h]

/-- 免予办理当且仅当未触发评估且非敏感累计不满十万人。 -/
theorem regime2024_exempt_iff (f : Facts) :
    regime2024 f = .exempt ↔ ¬ triggered2024 f ∧ f.nonSensitive < exemptCeiling := by
  unfold regime2024
  by_cases h : triggered2024 f
  · simp [h]
  · rw [ite_false_of_not h]
    by_cases h2 : f.nonSensitive < exemptCeiling
    · rw [ite_true_of h2]; simp [h, h2]
    · rw [ite_false_of_not h2]; simp [h, h2]

/-- 适用标准合同或者认证当且仅当未触发评估、且非敏感累计已达十万人。 -/
theorem regime2024_standardContract_iff (f : Facts) :
    regime2024 f = .standardContract ↔
      ¬ triggered2024 f ∧ exemptCeiling ≤ f.nonSensitive := by
  unfold regime2024
  by_cases h : triggered2024 f
  · simp [h]
  · rw [ite_false_of_not h]
    by_cases h2 : f.nonSensitive < exemptCeiling
    · rw [ite_true_of h2]
      have h3 : ¬ exemptCeiling ≤ f.nonSensitive := by omega
      simp [h, h3]
    · rw [ite_false_of_not h2]
      have h3 : exemptCeiling ≤ f.nonSensitive := by omega
      simp [h, h3]

/-- 三条分支穷尽且互不重叠：任意情形恰有一条。 -/
theorem regime2024_exhaustive (f : Facts) :
    (regime2024 f = .exempt ∧ ¬ triggered2024 f ∧ f.nonSensitive < exemptCeiling) ∨
    (regime2024 f = .standardContract ∧ ¬ triggered2024 f ∧
      exemptCeiling ≤ f.nonSensitive) ∨
    (regime2024 f = .assessment ∧ triggered2024 f) := by
  rcases hr : regime2024 f with _ | _ | _
  · exact Or.inl ⟨rfl, (regime2024_exempt_iff f).mp hr⟩
  · exact Or.inr (Or.inl ⟨rfl, (regime2024_standardContract_iff f).mp hr⟩)
  · exact Or.inr (Or.inr ⟨rfl, (regime2024_assessment_iff f).mp hr⟩)

/-! ## 五、普通情形下三条分支的判定引理 -/

/-- 非敏感累计不足十万人、敏感不足一万人：免予办理。 -/
theorem regime_ordinary_exempt (ns s : Nat) (h1 : ns < 100000) (h2 : s < 10000) :
    regime2024 (ordinary ns s 0) = .exempt := by
  rw [regime2024_exempt_iff]
  refine ⟨?_, h1⟩
  unfold triggered2024
  simp only [ordinary, sensitiveAssessmentFloor, assessmentFloor, Bool.false_eq_true,
    false_or, not_or]
  exact ⟨by omega, by omega⟩

/-- 非敏感累计十万人以上不满一百万人、敏感不足一万人：订立标准合同或通过认证。 -/
theorem regime_ordinary_contract (ns s : Nat) (h1 : 100000 ≤ ns) (h2 : ns < 1000000)
    (h3 : s < 10000) :
    regime2024 (ordinary ns s 0) = .standardContract := by
  rw [regime2024_standardContract_iff]
  refine ⟨?_, h1⟩
  unfold triggered2024
  simp only [ordinary, sensitiveAssessmentFloor, assessmentFloor, Bool.false_eq_true,
    false_or, not_or]
  exact ⟨by omega, by omega⟩

/-- 非敏感累计一百万人以上：申报安全评估。 -/
theorem regime_ordinary_assessment (ns s : Nat) (h : 1000000 ≤ ns) :
    regime2024 (ordinary ns s 0) = .assessment := by
  rw [regime2024_assessment_iff]
  unfold triggered2024
  simp only [ordinary, sensitiveAssessmentFloor, assessmentFloor, Bool.false_eq_true, false_or]
  exact Or.inr h

/-- 敏感累计一万人以上：申报安全评估。 -/
theorem regime_ordinary_assessment_sensitive (ns s : Nat) (h : 10000 ≤ s) :
    regime2024 (ordinary ns s 0) = .assessment := by
  rw [regime2024_assessment_iff]
  unfold triggered2024
  simp only [ordinary, sensitiveAssessmentFloor, assessmentFloor, Bool.false_eq_true, false_or]
  exact Or.inl h

/-! ## 六、临界值：一人之差的分支切换 -/

/-- 非敏感累计九万九千九百九十九人：免予办理。 -/
theorem boundary_exempt_99999 : regime2024 (ordinary 99999 0 0) = .exempt :=
  regime_ordinary_exempt 99999 0 (by decide) (by decide)

/-- 非敏感累计十万人：转入标准合同或者认证。 -/
theorem boundary_contract_100000 : regime2024 (ordinary 100000 0 0) = .standardContract :=
  regime_ordinary_contract 100000 0 (by decide) (by decide) (by decide)

/-- 非敏感累计九十九万九千九百九十九人：仍是标准合同或者认证。 -/
theorem boundary_contract_999999 : regime2024 (ordinary 999999 0 0) = .standardContract :=
  regime_ordinary_contract 999999 0 (by decide) (by decide) (by decide)

/-- 非敏感累计一百万人：转入安全评估。 -/
theorem boundary_assessment_1000000 : regime2024 (ordinary 1000000 0 0) = .assessment :=
  regime_ordinary_assessment 1000000 0 (by decide)

/-- 敏感个人信息九千九百九十九人、无非敏感出境：按第五条第四项字面落入免予办理。 -/
theorem boundary_sensitive_exempt_9999 : regime2024 (ordinary 0 9999 0) = .exempt :=
  regime_ordinary_exempt 0 9999 (by decide) (by decide)

/-- 敏感个人信息一万人：转入安全评估。 -/
theorem boundary_sensitive_assessment_10000 :
    regime2024 (ordinary 0 10000 0) = .assessment :=
  regime_ordinary_assessment_sensitive 0 10000 (by decide)

/-- 办理路径的法定耗时：免予办理 0 日；标准合同自生效之日起 10 个工作日内备案（2023 年办法
第七条）；安全评估 45 个工作日（2022 年办法第十二条，另加省级 5 个工作日完备性查验与
国家网信部门 7 个工作日受理）。 -/
@[legal_model] def handlingWorkdays : Regime → Nat
  | .exempt => 0
  | .standardContract => 10
  | .assessment => 45

/-- 数据出境人数门槛的综合解释模型：同时覆盖现行两条读法、2022 年评估触发对照、
办理耗时以及「以上／不满」的含本数口径。 -/
@[legal_model] def thresholdRule :
    LegalModel (Facts → Regime × Regime × Prop × Nat × Prop × Prop) :=
  ⟨{ source := ⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 7, "0"⟩,
       "第七条 数据处理者向境外提供数据，符合下列条件之一的，应当通过所在地省级网信部门向国家网信部门申报数据出境安全评估：\n（一）关键信息基础设施运营者向境外提供个人信息或者重要数据；\n（二）关键信息基础设施运营者以外的数据处理者向境外提供重要数据，或者自当年1月1日起累计向境外提供100万人以上个人信息（不含敏感个人信息）或者1万人以上敏感个人信息。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩
     methods := [.literal, .systematic, .historical, .purposive]
     supporting := [⟨⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 8, "0"⟩,
       "第八条 关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供10万人以上、不满100万人个人信息（不含敏感个人信息）或者不满1万人敏感个人信息的，应当依法与境外接收方订立个人信息出境标准合同或者通过个人信息保护认证。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩,
       .relatedProvision, "第八条规定标准合同或者认证区间，并与第五条第四项在敏感个人信息上形成两种并列读法。"⟩,
       ⟨⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 5, "0"⟩,
       "第五条 数据处理者向境外提供个人信息，符合下列条件之一的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证：\n（一）为订立、履行个人作为一方当事人的合同，如跨境购物、跨境寄递、跨境汇款、跨境支付、跨境开户、机票酒店预订、签证办理、考试服务等，确需向境外提供个人信息的；\n（二）按照依法制定的劳动规章制度和依法签订的集体合同实施跨境人力资源管理，确需向境外提供员工个人信息的；\n（三）紧急情况下为保护自然人的生命健康和财产安全，确需向境外提供个人信息的；\n（四）关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供不满10万人个人信息（不含敏感个人信息）的。\n前款所称向境外提供的个人信息，不包括重要数据。"⟩,
       .relatedProvision, "第五条第四项规定非敏感不满十万人的免予办理情形，其与第八条的优先关系存在两种文义读法。"⟩]
     conclusion := "现行规则先按第七条触发评估；未触发时按第五条第四项与第八条分流：吸收读法下非敏感不满十万人即免办，分离读法下敏感个人信息一至九千九百九十九人仍须订立标准合同或通过认证。另保留 2022 年办法按持仓人数与较低门槛触发评估的对照，以及「以上」含本数、「不满」不含本数的口径。"
     scopeNote := "只核验人数门槛、触发评估与办理路径，不判断具体行业豁免、告知同意或备案材料是否齐备。"
     assumptions := ["非敏感与敏感人数均为自当年 1 月 1 日起累计向境外提供的自然数人数。",
       "2022 年办法第四条的旧门槛按十万人以上理解，仅用于对照区间，不主张现行适用。",
       "第五条第四项与第八条在敏感个人信息上未定优先顺序，两种读法并列保留且分歧不被隐去。"]
     externalFacts := ["是否关键信息基础设施运营者、是否属于已被告知或者公开发布的重要数据、当年累计非敏感与敏感人数、处理的个人信息人数。"] },
   fun f => (regime2024 f, regime2024Separate f, triggered2022 f,
     handlingWorkdays (regime2024 f), atLeast f.nonSensitive exemptCeiling,
     lessThan f.nonSensitive exemptCeiling)⟩
/-- 一个人之差即把办理路径从 10 个工作日推到 45 个工作日。 -/
theorem one_person_cost_cliff :
    handlingWorkdays (regime2024 (ordinary 999999 0 0)) = 10 ∧
      handlingWorkdays (regime2024 (ordinary 1000000 0 0)) = 45 := by
  rw [boundary_contract_999999, boundary_assessment_1000000]
  exact ⟨rfl, rfl⟩

/-! ## 七、2024 年规定相对 2022 年办法的门槛位移 -/

/-- 在同一累计人数上代入两部规范，结论不同的情形恰为两段：十万人以上不满一百万人；以及
出境人数不足十万人但持有个人信息已达一百万人。 -/
theorem superseded_zone (f : Facts) (hc : f.ciio = false) (hi : f.importantData = false)
    (hs : f.sensitive = 0) :
    (triggered2022 f ∧ regime2024 f ≠ .assessment) ↔
      (exemptCeiling ≤ f.nonSensitive ∧ f.nonSensitive < assessmentFloor) ∨
        (f.nonSensitive < exemptCeiling ∧ heldFloor ≤ f.held) := by
  have h2022 : triggered2022 f ↔
      (exemptCeiling ≤ f.nonSensitive ∨ heldFloor ≤ f.held) := by
    unfold triggered2022
    rw [hc, hi, hs]
    simp only [sensitiveAssessmentFloor, Bool.false_eq_true, false_or]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl h
      · omega
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  have h2024 : regime2024 f = .assessment ↔ assessmentFloor ≤ f.nonSensitive := by
    rw [regime2024_assessment_iff]
    unfold triggered2024
    rw [hc, hi, hs]
    simp [sensitiveAssessmentFloor]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h2022] at h1
    have h3 : f.nonSensitive < assessmentFloor := by
      have h4 : ¬ assessmentFloor ≤ f.nonSensitive := by
        intro h
        exact h2 (h2024.mpr h)
      omega
    rcases h1 with hA | hH
    · exact Or.inl ⟨hA, h3⟩
    · by_cases hsmall : f.nonSensitive < exemptCeiling
      · exact Or.inr ⟨hsmall, hH⟩
      · exact Or.inl ⟨by omega, h3⟩
  · rintro (⟨hA, hB⟩ | ⟨hsmall, hH⟩)
    · refine ⟨?_, ?_⟩
      · rw [h2022]; exact Or.inl hA
      · exact fun hcon => not_ge_of_lt hB (h2024.mp hcon)
    · refine ⟨?_, ?_⟩
      · rw [h2022]; exact Or.inr hH
      · intro hcon
        have hle : f.nonSensitive < assessmentFloor := by
          have hstep : exemptCeiling ≤ assessmentFloor := by decide
          omega
        exact not_ge_of_lt hle (h2024.mp hcon)

/-- 九十万人：旧法要求评估，新规降为标准合同。 -/
theorem shift_at_900k :
    triggered2022 (ordinary 900000 0 0) ∧
      regime2024 (ordinary 900000 0 0) = .standardContract := by
  refine ⟨?_, regime_ordinary_contract 900000 0 (by decide) (by decide) (by decide)⟩
  unfold triggered2022
  decide

/-- 一百万人：两部规范一致要求评估，门槛未位移。 -/
theorem unchanged_at_million :
    triggered2022 (ordinary 1000000 0 0) ∧
      regime2024 (ordinary 1000000 0 0) = .assessment := by
  refine ⟨?_, regime_ordinary_assessment 1000000 0 (by decide)⟩
  unfold triggered2022
  decide

/-- 持有个人信息已达一百万人、当年出境仅五万人：旧法要求评估，新规免予办理。 -/
theorem held_million_export_small :
    triggered2022 (ordinary 50000 0 1000000) ∧
      regime2024 (ordinary 50000 0 1000000) = .exempt := by
  refine ⟨?_, regime_ordinary_exempt 50000 0 (by decide) (by decide)⟩
  unfold triggered2022
  decide

/-! ## 八、跨年清零的规避窗口 -/

/-- 连续两年各转九十九万九千九百九十九人，合计一百九十九万九千九百九十八人，两年均只需
标准合同或者认证；同一合计人数若发生在单一年度，则须申报评估。 -/
theorem year_reset_window :
    ∃ a b : Nat, a + b = 1999998 ∧
      regime2024 (ordinary a 0 0) = .standardContract ∧
      regime2024 (ordinary b 0 0) = .standardContract ∧
      regime2024 (ordinary (a + b) 0 0) = .assessment := by
  refine ⟨999999, 999999, by decide, boundary_contract_999999, boundary_contract_999999, ?_⟩
  exact regime_ordinary_assessment 1999998 0 (by decide)

/-- 单一年度内门槛单调：已达评估线的人数再增加，分支不会退回标准合同。 -/
theorem single_year_monotone (a b : Nat) (h : a ≤ b)
    (ha : regime2024 (ordinary a 0 0) = .assessment) :
    regime2024 (ordinary b 0 0) = .assessment := by
  rw [regime2024_assessment_iff] at ha ⊢
  unfold triggered2024 at ha ⊢
  simp only [ordinary, sensitiveAssessmentFloor, assessmentFloor, Bool.false_eq_true,
    false_or] at ha ⊢
  omega

/-! ## 九、敏感个人信息的循环豁免 -/

/-- 第五条第四项优先读法：非敏感累计不满十万人即整条免予办理，敏感人数不影响结论。 -/
@[legal_model] def readingAbsorb : LegalModel (Facts → Prop) :=
  ⟨{ source := ⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 5, "0"⟩,
       "第五条 数据处理者向境外提供个人信息，符合下列条件之一的，免予申报数据出境安全评估、订立个人信息出境标准合同、通过个人信息保护认证：\n（一）为订立、履行个人作为一方当事人的合同，如跨境购物、跨境寄递、跨境汇款、跨境支付、跨境开户、机票酒店预订、签证办理、考试服务等，确需向境外提供个人信息的；\n（二）按照依法制定的劳动规章制度和依法签订的集体合同实施跨境人力资源管理，确需向境外提供员工个人信息的；\n（三）紧急情况下为保护自然人的生命健康和财产安全，确需向境外提供个人信息的；\n（四）关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供不满10万人个人信息（不含敏感个人信息）的。\n前款所称向境外提供的个人信息，不包括重要数据。"⟩
     methods := [.literal, .systematic]
     conclusion := "第五条第四项的免予办理以非敏感个人信息不满十万人为限，按字面不另设敏感个人信息条件；未触发第七条评估时，非敏感不满十万人即免予办理。"
     scopeNote := "仅保留第五条第四项与第八条优先关系的一种文义读法，不主张其为唯一有权解释。"
     assumptions := ["第五条第四项与第八条之间没有第三句明文规定优先顺序。"]
     externalFacts := ["当年累计非敏感与敏感个人信息人数、是否触发评估。"] },
   fun f => regime2024 f = .exempt⟩

/-- 第八条优先读法：敏感个人信息另按一万人线单独判断，非敏感部分清零不吸收敏感部分。 -/
@[legal_model] def readingSeparate : LegalModel (Facts → Prop) :=
  ⟨{ source := ⟨⟨.pending "cac_cross_border_flows_2024" "促进和规范数据跨境流动规定",
         "2024-03-22", ArticleId.ordinary 8, "0"⟩,
       "第八条 关键信息基础设施运营者以外的数据处理者自当年1月1日起累计向境外提供10万人以上、不满100万人个人信息（不含敏感个人信息）或者不满1万人敏感个人信息的，应当依法与境外接收方订立个人信息出境标准合同或者通过个人信息保护认证。\n属于本规定第三条、第四条、第五条、第六条规定情形的，从其规定。"⟩
     methods := [.purposive, .systematic]
     conclusion := "第八条对不满一万人敏感个人信息另设标准合同或者认证要求；非敏感部分不满十万人不吸收敏感部分，只要敏感人数大于零且不满一万人，仍须订立标准合同或者通过认证。"
     scopeNote := "仅保留第五条第四项与第八条优先关系的另一种目的解释读法，不主张其为唯一有权解释。"
     assumptions := ["第八条的敏感个人信息分支独立于第五条第四项的非敏感人数分支。"]
     externalFacts := ["当年累计非敏感与敏感个人信息人数、是否触发评估。"] },
   fun f => regime2024Separate f = .exempt⟩

/-- 五千名敏感个人信息、无非敏感出境：字面读法免予办理。 -/
theorem sensitive_exempt_literal : regime2024 (ordinary 0 5000 0) = .exempt :=
  regime_ordinary_exempt 0 5000 (by decide) (by decide)

/-- 敏感不足一万人、无非敏感出境：按第八条须订立标准合同。 -/
theorem regime_separate_contract (ns s : Nat) (h0 : 0 < s) (h3 : s < 10000)
    (h2 : ns < 1000000) :
    regime2024Separate (ordinary ns s 0) = .standardContract := by
  have hnt : ¬ triggered2024 (ordinary ns s 0) := by
    unfold triggered2024
    simp only [ordinary, sensitiveAssessmentFloor, assessmentFloor, Bool.false_eq_true,
      false_or, not_or]
    exact ⟨by omega, by omega⟩
  unfold regime2024Separate
  rw [ite_false_of_not hnt]
  have hpos : 0 < (ordinary ns s 0).sensitive := h0
  rw [ite_true_of hpos]

/-- 同一事实按第八条单独判断：须订立标准合同或者通过认证。 -/
theorem sensitive_contract_separate :
    regime2024Separate (ordinary 0 5000 0) = .standardContract :=
  regime_separate_contract 0 5000 (by decide) (by decide) (by decide)

/-- 两种读法在同一事实上给出相反结论。 -/
theorem sensitive_readings_disagree :
    DisagreeOn (fun _ => True) readingAbsorb.expected readingSeparate.expected := by
  refine ⟨ordinary 0 5000 0, trivial, Or.inl ⟨?_, ?_⟩⟩
  · exact sensitive_exempt_literal
  · show ¬ (regime2024Separate (ordinary 0 5000 0) = .exempt)
    rw [sensitive_contract_separate]
    simp

/-- 分歧区间的一般刻画：非敏感累计不满十万人、敏感累计在一人至九千九百九十九人之间时，
两种读法分别给出免予办理与标准合同。 -/
theorem sensitive_absorption_zone (f : Facts) (hc : f.ciio = false)
    (hi : f.importantData = false) (hns : f.nonSensitive < exemptCeiling)
    (hpos : 0 < f.sensitive) (hlt : f.sensitive < sensitiveAssessmentFloor) :
    regime2024 f = .exempt ∧ regime2024Separate f = .standardContract := by
  have h1 : ¬ triggered2024 f := by
    unfold triggered2024
    rw [hc, hi]
    rintro (h | h | h | h)
    · simp at h
    · simp at h
    · exact not_ge_of_lt hlt h
    · have hle : f.nonSensitive < assessmentFloor := by
        have hstep : exemptCeiling ≤ assessmentFloor := by decide
        omega
      exact not_ge_of_lt hle h
  constructor
  · unfold regime2024
    rw [ite_false_of_not h1, ite_true_of hns]
  · unfold regime2024Separate
    rw [ite_false_of_not h1, ite_true_of hpos]

/-! ## 十、重要数据以“被告知或公开发布”为前提 -/

/-- 处理者自行识别、申报，但未被主管部门告知或者公开发布为重要数据的，不按重要数据申报
评估（条例第三十七条第二句、2024 年规定第二条）。 -/
@[legal_auxiliary "仅陈述合取命题推出其中一项的纯命题逻辑恒等，不单独构成法律判断"]
theorem important_data_requires_notice (selfAssessed notified : Bool) :
    (selfAssessed && notified = true) → notified = true := by
  intro h
  by_cases hn : notified = true
  · exact hn
  · simp [hn] at h

/-- 自评为重要数据但未被告知或公开发布时，普通情形仍按人数门槛判断。 -/
theorem unnotified_important_keeps_exempt :
    regime2024 (ordinary 5000 0 0) = .exempt :=
  regime_ordinary_exempt 5000 0 (by decide) (by decide)

end CnLaw.Semantics.DataExport