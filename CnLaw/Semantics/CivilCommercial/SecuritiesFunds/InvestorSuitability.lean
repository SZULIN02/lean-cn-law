import CnLaw.Kernel.Interpretation

/-!
# 证券期货投资者适当性：分类、类别转化与不匹配销售的三个出口

《证券期货投资者适当性管理办法》（证监会令第 130 号，2017-07-01 施行；经证监会令第 177 号、
第 202 号两次修正）第七条至第十三条、第十五条至第二十二条、第三十六条第二款、第三十九条至
第四十一条。本模块证明五组结论：

1. 普通投资者与专业投资者是按第八条数值条件互补划分的，"专业"不看身份就看数字，
   而两套数值口径（法人及其他组织 / 自然人）互不借用；
2. 类别转化是单向不对称的：专业转普通只要书面告知，普通转专业要申请、要评估、还要经营机构
   同意；并且第八条第（一）至（三）项的专业投资者既不能按第十一条第二款选择转普通，
   也不适用第十一条第三款的转化申请；
3. 自然人"从业资格"这一支只补投资经历、不补资产收入，而第十一条第三款没有这一支，
   所以靠注册会计师、律师身份进来的专业投资者，反而不满足转化申请的年限要件；
4. 第三十六条第二款的名录等级是下限，机构自评低于名录等级会把"必须先警示"看成"可以直接卖"；
5. 第十九条、第二十二条第（一）（三）（五）项把不匹配销售切成"可以卖 / 警示后可以卖 / 禁止"
   三个出口，其中主动推介与投资者主动要求走不同出口，准入不达标与最低类别投资者没有出口。

版本提示：条文取证监会规章库公布的 2020 年修正文本。证监会令第 202 号（2022-08-12）的修改
涉及第一条、第二条第二款、第三十八条至第四十条、第四十一条第（十）项，本模块所引条文不在
修改范围内；以重新公布的 2022 年修正文本逐字复核仍应由维护者确认（见专题笔记）。

金额一律为整数元，经历按完整年计。零 `sorry`、零 `native_decide`、零自定义公理。
-/

namespace CnLaw.Semantics.SecuritiesFunds.InvestorSuitability

/-! ## 一、门槛常量（单位：元） -/

/-- 第八条第（四）项：法人或者其他组织最近 1 年末净资产不低于 2000 万元。 -/
def proEntityNetAssets : Nat := 20000000

/-- 第八条第（四）项：最近 1 年末金融资产不低于 1000 万元。 -/
def proEntityFinAssets : Nat := 10000000

/-- 第八条第（四）（五）项：投资经历 2 年以上。 -/
def proExperienceYears : Nat := 2

/-- 第八条第（五）项：自然人金融资产不低于 500 万元。 -/
def proIndividualFinAssets : Nat := 5000000

/-- 第八条第（五）项：自然人最近 3 年个人年均收入不低于 50 万元。 -/
def proIndividualIncome : Nat := 500000

/-- 第十一条第三款第（一）项：转化申请要求净资产不低于 1000 万元。 -/
def convEntityNetAssets : Nat := 10000000

/-- 第十一条第三款第（一）项：转化申请要求金融资产不低于 500 万元。 -/
def convEntityFinAssets : Nat := 5000000

/-- 第十一条第三款：转化申请要求投资经历 1 年以上。 -/
def convExperienceYears : Nat := 1

/-- 第十一条第三款第（二）项：自然人转化申请要求金融资产不低于 300 万元。 -/
def convIndividualFinAssets : Nat := 3000000

/-- 第十一条第三款第（二）项：自然人转化申请要求最近 3 年年均收入不低于 30 万元。 -/
def convIndividualIncome : Nat := 300000

/-! ## 二、身份与可核对事实 -/

/-- 投资者身份。第八条对法人或者其他组织、自然人设不同数值口径。 -/
inductive Kind where
  /-- 法人或者其他组织。 -/
  | entity
  /-- 自然人。 -/
  | individual
  deriving DecidableEq, Repr

/-- 第八条第（一）至（三）项：不看数值、按身份直接构成专业投资者的三类主体。 -/
inductive StatusClass where
  /-- 第（一）项：经金融监管部门批准设立的金融机构、备案或登记的子公司与私募基金管理人。 -/
  | licensedInstitution
  /-- 第（二）项：上述机构面向投资者发行的理财产品。 -/
  | issuedProduct
  /-- 第（三）项：养老基金、社会公益基金、合格境外机构投资者。 -/
  | pensionOrQualifiedForeign
  deriving DecidableEq, Repr

/-- 一名投资者的可核对事实。金额、收入与年限由外部核实，模型不判断其真实性；
第八条第二款对"金融资产"的范围（银行存款、股票、债券、基金份额、资产管理计划、
银行理财产品、信托计划、保险产品、期货及其他衍生产品等）也不在本模块内展开。 -/
structure Investor where
  /-- 最近 1 年末净资产。 -/
  netAssets : Nat
  /-- 最近 1 年末金融资产。 -/
  finAssets : Nat
  /-- 最近 3 年个人年均收入。 -/
  avg3Income : Nat
  /-- 证券、基金、期货、黄金、外汇等投资经历年数。 -/
  investYears : Nat
  /-- 金融产品设计、投资、风险管理及相关工作经历年数。 -/
  financeWorkYears : Nat
  /-- 第（五）项第 2 目后段：第（一）项机构的高级管理人员、注册会计师、律师。 -/
  seniorOrCertified : Bool
  /-- 第（一）至（三）项的身份情形；`none` 表示不属于这三项。 -/
  status : Option StatusClass
  deriving DecidableEq, Repr

/-! ## 三、第八条与第十条：两类投资者 -/

/-- 第八条第（四）项：三个条件同时满足。 -/
def entityNumeric (i : Investor) : Bool :=
  decide (proEntityNetAssets ≤ i.netAssets ∧ proEntityFinAssets ≤ i.finAssets ∧
    proExperienceYears ≤ i.investYears)

/-- 第八条第（五）项第 1 目：金融资产或者年均收入，二者取一。 -/
def individualFinancial (i : Investor) : Bool :=
  decide (proIndividualFinAssets ≤ i.finAssets ∨ proIndividualIncome ≤ i.avg3Income)

/-- 第八条第（五）项第 2 目：投资经历、金融相关工作经历、从业资格三选一。 -/
def individualExperience (i : Investor) : Bool :=
  decide (proExperienceYears ≤ i.investYears ∨ proExperienceYears ≤ i.financeWorkYears) ||
    i.seniorOrCertified

/-- 第八条第（四）（五）项的数值型专业投资者。 -/
def numericProfessional (k : Kind) (i : Investor) : Bool :=
  match k with
  | .entity => entityNumeric i
  | .individual => individualFinancial i && individualExperience i

/-- 第八条：符合下列条件之一的是专业投资者。身份型与数值型是"或"的关系。 -/
def professional (k : Kind) (i : Investor) : Bool :=
  i.status.isSome || numericProfessional k i

/-- 第十条第一款：专业投资者之外的投资者为普通投资者。 -/
def ordinary (k : Kind) (i : Investor) : Bool := !professional k i

theorem professional_or_ordinary (k : Kind) (i : Investor) :
    professional k i = true ∨ ordinary k i = true := by
  unfold ordinary
  cases professional k i <;> simp

theorem not_both (k : Kind) (i : Investor) :
    ¬ (professional k i = true ∧ ordinary k i = true) := by
  unfold ordinary
  intro h
  cases professional k i <;> simp at h

theorem ordinary_iff (k : Kind) (i : Investor) :
    ordinary k i = true ↔ professional k i = false := by
  unfold ordinary
  cases professional k i <;> simp

/-- 第八条第（一）至（三）项：身份成立即为专业投资者，不看任何数值。 -/
theorem status_professional (k : Kind) (i : Investor) (h : i.status.isSome = true) :
    professional k i = true := by
  unfold professional
  simp [h]

/-- 第八条第（四）项不看收入：同一法人换一个年均收入，判定不变。 -/
theorem entity_income_irrelevant (i : Investor) (x : Nat) :
    numericProfessional .entity { i with avg3Income := x } = numericProfessional .entity i := by
  simp [numericProfessional, entityNumeric]

/-- 第八条第（五）项不看净资产：同一自然人换一个净资产，判定不变。 -/
theorem individual_net_assets_irrelevant (i : Investor) (x : Nat) :
    numericProfessional .individual { i with netAssets := x } =
      numericProfessional .individual i := by
  simp [numericProfessional, individualFinancial, individualExperience]

/-- 第八条第（四）项只认投资经历，金融相关工作经历不能替代。 -/
theorem entity_finance_work_irrelevant (i : Investor) (x : Nat) :
    numericProfessional .entity { i with financeWorkYears := x } = numericProfessional .entity i := by
  simp [numericProfessional, entityNumeric]

/-- 从业资格这一支只在第（五）项，法人口径里没有。 -/
theorem entity_senior_irrelevant (i : Investor) (b : Bool) :
    numericProfessional .entity { i with seniorOrCertified := b } = numericProfessional .entity i := by
  simp [numericProfessional, entityNumeric]

/-- 恰好满足第（四）项三个条件的法人。 -/
def entityAtFloor : Investor :=
  ⟨proEntityNetAssets, proEntityFinAssets, 0, proExperienceYears, 0, false, none⟩

/-- 只看金融资产就够的自然人。 -/
def individualByAssets : Investor :=
  ⟨0, proIndividualFinAssets, 0, proExperienceYears, 0, false, none⟩

theorem entity_at_floor : numericProfessional .entity entityAtFloor = true := by decide

/-- "不低于"含本数：净资产少一元就不成立。 -/
theorem entity_net_assets_one_yuan_short :
    numericProfessional .entity { entityAtFloor with netAssets := 19999999 } = false := by decide

theorem entity_fin_assets_one_yuan_short :
    numericProfessional .entity { entityAtFloor with finAssets := 9999999 } = false := by decide

theorem entity_experience_short :
    numericProfessional .entity { entityAtFloor with investYears := 1 } = false := by decide

theorem individual_assets_at_floor :
    numericProfessional .individual individualByAssets = true := by decide

/-- 金融资产差一元、收入差一元、经历够：仍不成立。 -/
theorem individual_one_yuan_short :
    numericProfessional .individual ⟨0, 4999999, 499999, 2, 0, false, none⟩ = false := by
  decide

/-- 净资产五千万、金融资产差一元、收入差一元：口径错，判定就不成立。 -/
theorem individual_net_worth_irrelevant_witness :
    numericProfessional .individual ⟨50000000, 4999999, 499999, 2, 0, false, none⟩ = false := by
  decide

/-- 金融资产五千万、净资产差一元：同样不成立，第（四）项要的是净资产与金融资产同时达标。 -/
theorem entity_fin_assets_irrelevant_witness :
    numericProfessional .entity ⟨19999999, 50000000, 100000000, 2, 50, true, none⟩ = false := by
  decide

theorem individual_income_path :
    numericProfessional .individual ⟨0, 0, 500000, 2, 0, false, none⟩ = true := by decide

theorem individual_neither_path :
    numericProfessional .individual ⟨0, 4999999, 499999, 2, 0, false, none⟩ = false := by
  decide

/-- 财务条件不达标时，年限再长、身份再多也不算。 -/
theorem individual_experience_not_enough_alone :
    numericProfessional .individual ⟨0, 0, 0, 30, 30, true, none⟩ = false := by decide

/-- 第（五）项第 2 目后段：注册会计师、律师经身份认定后可以补上经历这一支。 -/
theorem individual_senior_substitutes_experience :
    numericProfessional .individual ⟨0, 5000000, 0, 0, 0, true, none⟩ = true := by decide

/-- 但替代不了财务条件。 -/
theorem individual_senior_needs_financial :
    numericProfessional .individual ⟨0, 4999999, 0, 0, 0, true, none⟩ = false := by decide

/-- 第（一）项金融机构：数值全为零也仍是专业投资者。 -/
def licensedPro : Investor := ⟨0, 0, 0, 0, 0, false, some .licensedInstitution⟩

theorem status_ignores_numbers : professional .entity licensedPro = true := by decide

theorem status_only_not_numeric : numericProfessional .entity licensedPro = false := by decide

/-! ## 四、第十一条至第十二条：类别转化的不对称 -/

/-- 第十一条第二款：符合第八条第（四）（五）项的专业投资者可以书面告知转为普通投资者。
条文只点这两项，身份型专业投资者不在其中。 -/
def canDowngrade (k : Kind) (i : Investor) : Bool := numericProfessional k i

/-- 第十一条第二款的转化：只有书面告知，条文没有给经营机构同意权。 -/
def downgraded (k : Kind) (i : Investor) (notice : Bool) : Bool := canDowngrade k i && notice

/-- 第十一条第三款第（一）项：法人或者其他组织的转化申请门槛。 -/
def conversionEntity (i : Investor) : Bool :=
  decide (convEntityNetAssets ≤ i.netAssets ∧ convEntityFinAssets ≤ i.finAssets ∧
    convExperienceYears ≤ i.investYears)

/-- 第十一条第三款第（二）项：自然人的转化申请门槛。 -/
def conversionIndividual (i : Investor) : Bool :=
  decide (convIndividualFinAssets ≤ i.finAssets ∨ convIndividualIncome ≤ i.avg3Income) &&
    decide (convExperienceYears ≤ i.investYears ∨ convExperienceYears ≤ i.financeWorkYears)

/-- 第十一条第三款：普通投资者申请转为专业投资者的较低门槛。 -/
def conversionApplication (k : Kind) (i : Investor) : Bool :=
  match k with
  | .entity => conversionEntity i
  | .individual => conversionIndividual i

theorem conversionApplication_entity (i : Investor) :
    conversionApplication .entity i = conversionEntity i := rfl

theorem conversionApplication_individual (i : Investor) :
    conversionApplication .individual i = conversionIndividual i := rfl

/-- 第十一条第三款的程序：申请、评估、经营机构自主决定。 -/
structure Decision where
  /-- 第十二条：普通投资者以书面形式提出申请。 -/
  applied : Bool
  /-- 第十一条第三款：经营机构有权自主决定是否同意其转化。 -/
  approved : Bool
  deriving DecidableEq, Repr

/-- 转化是否完成：申请条件、申请行为、机构同意三项同时成立。 -/
def converted (k : Kind) (i : Investor) (d : Decision) : Bool :=
  conversionApplication k i && d.applied && d.approved

/-- 第八条第（四）项的门槛严于第十一条第三款第（一）项，所以已有的专业资格足以支撑申请。 -/
theorem entity_professional_implies_application (i : Investor)
    (h : numericProfessional .entity i = true) : conversionApplication .entity i = true := by
  rw [conversionApplication_entity]
  unfold numericProfessional entityNumeric at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [proEntityNetAssets, proEntityFinAssets, proExperienceYears] at h1 h2 h3
  unfold conversionEntity convEntityNetAssets convEntityFinAssets convExperienceYears
  simp only [decide_eq_true_eq]
  exact ⟨by omega, by omega, by omega⟩

/-- 自然人的数值型专业资格（按年限走的这一支）也足以支撑转化申请。 -/
theorem individual_professional_years_imply_application (i : Investor)
    (hf : individualFinancial i = true)
    (hy : proExperienceYears ≤ i.investYears ∨ proExperienceYears ≤ i.financeWorkYears) :
    conversionApplication .individual i = true := by
  rw [conversionApplication_individual]
  unfold individualFinancial at hf
  simp only [decide_eq_true_eq] at hf
  unfold proIndividualFinAssets proIndividualIncome at hf
  unfold proExperienceYears at hy
  unfold conversionIndividual convIndividualFinAssets convIndividualIncome convExperienceYears
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨by omega, by omega⟩
/-- 但第十一条第三款没有"从业资格"这一支：靠注册会计师、律师身份进来的专业投资者，
虽符合第八条第（五）项，却不满足转化申请的年限要件。 -/
theorem senior_professional_cannot_apply :
    numericProfessional .individual ⟨0, 5000000, 0, 0, 0, true, none⟩ = true ∧
      conversionApplication .individual ⟨0, 5000000, 0, 0, 0, true, none⟩ = false := by
  decide

/-- 反向不成立：净资产一千万、金融资产五百万、经历一年的法人，可以申请，但还不是专业投资者。 -/
def convEntityWitness : Investor := ⟨10000000, 5000000, 0, 1, 0, false, none⟩

theorem application_not_professional :
    conversionApplication .entity convEntityWitness = true ∧
      numericProfessional .entity convEntityWitness = false := by decide

theorem conversion_needs_application_and_approval (k : Kind) (i : Investor) (d : Decision) :
    converted k i d = true ↔
      conversionApplication k i = true ∧ d.applied = true ∧ d.approved = true := by
  simp [converted, and_assoc]

theorem no_approval_no_conversion (k : Kind) (i : Investor) (d : Decision)
    (h : d.approved = false) : converted k i d = false := by
  simp [converted, h]

/-- 同一名符合第（四）项的法人：告知即降级，申请但未获同意仍不升级。 -/
theorem conversion_asymmetric :
    downgraded .entity entityAtFloor true = true ∧
      converted .entity entityAtFloor ⟨true, false⟩ = false ∧
        converted .entity entityAtFloor ⟨true, true⟩ = true := by
  decide

/-- 第（一）项金融机构不能按第十一条第二款选择成为普通投资者。 -/
theorem institutional_cannot_choose_ordinary :
    canDowngrade .entity licensedPro = false := by decide

/-- 它也不满足第十一条第三款"普通投资者"这一前提。 -/
theorem professional_cannot_apply_upgrade : ordinary .entity licensedPro = false := by decide

/-! ## 五、第三十六条第二款：名录等级是下限 -/

/-- 产品或者服务的风险等级。数值越大风险越高，具体档位由自律规则与经营机构确定。 -/
abbrev Level := Nat

/-- 第三十六条第二款末句：经营机构评估的风险等级不得低于名录规定的等级。 -/
def catalogueFloor (assessed catalog : Level) : Level := max assessed catalog

theorem catalogue_floor_binds (a c : Level) (h : a < c) : catalogueFloor a c = c := by
  simp [catalogueFloor, Nat.max_eq_right (Nat.le_of_lt h)]

/-- 一次销售的可核对状态。 -/
structure Sale where
  /-- 投资者的风险承受能力等级。 -/
  capacity : Level
  /-- 是否属于第三十六条第二款所指风险承受能力最低类别的投资者。 -/
  lowest : Bool
  /-- 是否普通投资者。 -/
  ordinary : Bool
  /-- 第十四条的投资者准入要求是否满足。 -/
  admitted : Bool
  /-- 是否符合投资者的投资目标。 -/
  objective : Bool
  /-- 产品或者服务的风险等级（已按第三十六条第二款取名录下限）。 -/
  level : Level
  deriving DecidableEq, Repr

/-- 风险等级高于风险承受能力。 -/
def exceeds (s : Sale) : Bool := decide (s.capacity < s.level)

theorem exceeds_iff (s : Sale) : exceeds s = true ↔ s.capacity < s.level := by
  simp [exceeds]

theorem matched_iff (s : Sale) : exceeds s = false ↔ s.level ≤ s.capacity := by
  simp [exceeds]

/-! ## 六、第十九条与第二十二条：不匹配销售的三个出口 -/

/-- 销售情形：经营机构主动推介，或者投资者主动要求。 -/
inductive Channel where
  /-- 经营机构主动推介（第二十二条第（三）（四）项）。 -/
  | recommend
  /-- 投资者主动要求购买（第十九条）。 -/
  | request
  deriving DecidableEq, Repr

/-- 结论三个出口：可以直接卖、经特别书面风险警示后可以卖、禁止。 -/
inductive Verdict where
  | allowed
  | allowedAfterWarning
  | forbidden
  deriving DecidableEq, Repr

/-- 第二十二条第（一）项的准入要求、第（三）项的主动推介、第（五）项的最低类别，
以及第十九条的特别程序。`warning` 是第十九条的特别书面风险警示，`insisted` 是投资者仍坚持购买。 -/
def verdict (s : Sale) (c : Channel) (warning insisted : Bool) : Verdict :=
  if !s.admitted then .forbidden
  else if !exceeds s then
    (if (c == .recommend) && s.ordinary && !s.objective then .forbidden else .allowed)
  else if (c == .recommend) && s.ordinary then .forbidden
  else if s.lowest then .forbidden
  else if (c == .request) && warning && insisted then .allowedAfterWarning
  else if c == .recommend then .allowed
  else .forbidden

/-- 第二十二条第（一）项没有例外：准入不达标，警示与坚持都不改变结论。 -/
theorem admission_blocks (s : Sale) (c : Channel) (w i : Bool) (h : s.admitted = false) :
    verdict s c w i = .forbidden := by
  simp [verdict, h]

/-- 第二十二条第（五）项没有例外：最低类别投资者，风险等级高于承受能力即禁止，
第十九条的特别程序救不回来。 -/
theorem lowest_blocks (s : Sale) (c : Channel) (w i : Bool)
    (hadm : s.admitted = true) (hx : exceeds s = true) (hl : s.lowest = true) :
    verdict s c w i = .forbidden := by
  cases hc : c
  · simp [verdict, hadm, hx, hl]
  · simp [verdict, hadm, hx, hl]

/-- 同一人、同一产品：主动推介禁止，投资者主动要求且经警示坚持则可以卖。 -/
theorem recommend_forbidden_request_saved :
    verdict ⟨2, false, true, true, true, 3⟩ .recommend true true = .forbidden ∧
      verdict ⟨2, false, true, true, true, 3⟩ .request true true = .allowedAfterWarning := by
  decide

/-- 只看第十九条会以为"主动要求就能买"，最低类别是它的例外。 -/
theorem lowest_never_saved :
    verdict ⟨2, true, true, true, true, 3⟩ .request true true = .forbidden := by decide

/-- 主动要求但没有特别书面警示，仍然不构成第十九条的出口。 -/
theorem request_without_warning :
    verdict ⟨2, false, true, true, true, 3⟩ .request false true = .forbidden := by decide

/-- 警示了但没有坚持，同样不行。 -/
theorem request_without_insistence :
    verdict ⟨2, false, true, true, true, 3⟩ .request true false = .forbidden := by decide

/-- 准入不达标时，第十九条的门槛条件全部满足也没有出口。 -/
theorem admission_short_witness :
    verdict ⟨2, false, true, false, true, 3⟩ .request true true = .forbidden := by decide

/-- 第二十二条第（三）项限的是普通投资者：同一超标产品推介给专业投资者，条文没有这一禁令。 -/
theorem professional_recommend_not_forbidden :
    verdict ⟨2, false, false, true, true, 3⟩ .recommend true true = .allowed := by decide

/-- 第二十二条第（四）项：风险等级匹配但不符合投资目标的主动推介，仍然禁止。 -/
theorem objective_mismatch_forbidden :
    verdict ⟨5, false, true, true, false, 3⟩ .recommend false false = .forbidden := by decide

/-- 机构自评二级、名录三级：按自评可以直接卖，按名录下限必须先走第十九条。 -/
theorem catalogue_floor_flips_verdict :
    verdict ⟨2, false, true, true, true, 2⟩ .request true true = .allowed ∧
      verdict ⟨2, false, true, true, true, catalogueFloor 2 3⟩ .request true true =
        .allowedAfterWarning := by
  decide

/-! ## 七、第三十九条至第四十一条：罚则对义务条文的覆盖 -/

/-- 第三十九条点名的条文（第二十二条按项另计）。 -/
def art39Articles : List Nat := [6, 18, 19, 20, 21, 23, 24, 33]

/-- 第三十九条覆盖的第二十二条款项：第（三）项至第（六）项。 -/
def art39Art22Items : List Nat := [3, 4, 5, 6]

/-- 第四十条点名的条文。 -/
def art40Articles : List Nat := [26, 27]

/-- 第四十条覆盖的第二十二条款项：第（一）项至第（二）项。 -/
def art40Art22Items : List Nat := [1, 2]

/-- 第四十一条第（十）项的兜底清单：第六条、第十八条至第二十四条、第二十六条、第二十七条、第三十三条。 -/
def art41ResidualArticles : List Nat := [6, 18, 19, 20, 21, 22, 23, 24, 26, 27, 33]

/-- 第四十一条第（一）至（九）项点名的条文。 -/
def art41ItemisedArticles : List Nat := [10, 11, 12, 13, 15, 16, 17, 25, 29, 30, 32]

/-- 第二十二条六个款项被第三十九条、第四十条各分走一半，没有重叠。 -/
theorem art22_items_split :
    art39Art22Items ++ art40Art22Items = [3, 4, 5, 6, 1, 2] ∧
      art40Art22Items.all (fun n => !art39Art22Items.contains n) = true := by
  unfold art39Art22Items art40Art22Items
  decide

/-- 第四十一条第（十）项的兜底清单正好等于第三十九条与第四十条点名条文的并集加上第二十二条。 -/
theorem residual_covers_union :
    art41ResidualArticles.all (fun n => (art39Articles ++ art40Articles ++ [22]).contains n) = true ∧
      (art39Articles ++ art40Articles ++ [22]).all
        (fun n => art41ResidualArticles.contains n) = true := by
  unfold art41ResidualArticles art39Articles art40Articles
  decide

/-- 第六条至第三十三条里，没有被任何一档罚则点名的条文只有六条。 -/
theorem articles_without_penalty :
    ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
        29, 30, 31, 32, 33].filter fun n =>
        !(art39Articles.contains n) && !(art40Articles.contains n) &&
          !(art41ResidualArticles.contains n) && !(art41ItemisedArticles.contains n)) =
      [7, 8, 9, 14, 28, 31] := by
  unfold art39Articles art40Articles art41ResidualArticles art41ItemisedArticles
  decide

/-! ## 八、边界例 -/

example : numericProfessional .entity entityAtFloor = true := by decide
example : numericProfessional .entity { entityAtFloor with netAssets := 19999999 } = false := by
  decide
example : professional .individual { individualByAssets with status := some .issuedProduct } =
    true := by decide
example : ordinary .individual individualByAssets = false := by decide
example : ordinary .individual ⟨0, 0, 0, 0, 0, false, none⟩ = true := by decide
example : converted .individual ⟨0, 3000000, 0, 1, 0, false, none⟩ ⟨true, true⟩ = true := by
  decide
example : converted .individual ⟨0, 2999999, 0, 1, 0, false, none⟩ ⟨true, true⟩ = false := by
  decide
example : catalogueFloor 4 2 = 4 := by decide
example : verdict ⟨3, false, true, true, true, 3⟩ .recommend false false = .allowed := by decide
example : verdict ⟨1, false, false, true, true, 3⟩ .request true true = .allowedAfterWarning := by
  decide

end CnLaw.Semantics.SecuritiesFunds.InvestorSuitability