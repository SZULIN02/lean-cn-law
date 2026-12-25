import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 耕地占用税的地区税额、调幅、搬迁免征、补缴与其他农用地
《中华人民共和国耕地占用税法》2018-12-29 通过（权威版本日 `2018-12-29`），2019-09-01 施行（`cn_05_053`）
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193037/content.html

本模块覆盖第3条计税依据、第4条分档幅度与省级适用税额确定程序及平均税额底线、第5条人均耕地低于
半亩地区的上调上限、第7条第3款农村居民减半与搬迁免征面积拆分、第8条改变用途补缴，以及第12条
其他农用地征税范围、降低幅度上限与直接为农业生产服务的生产设施不缴税，并提供逐条类型化
`@[norm_projection]` 原文对照（第4、5条存在上游 `CnLawNational.N` 引文截断，已如实保留完整
原文字符映射且不伪造未抽取句段的投影）。
-/

namespace CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates
open CnLaw CnLaw.Organization

/-- 实际占用面积为 units / scale 平方米，税额以分为单位保留分子与正分母。 -/
@[legal_model] def ordinaryCharge :
    LegalModel (Nat → Nat → Nat → Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 3, "1"⟩,
        "耕地占用税以纳税人实际占用的耕地面积为计税依据，按照规定的适用税额一次性征收，应纳税额为纳税人实际占用的耕地面积（平方米）乘以适用税额。"⟩
     methods := [.literal]
     conclusion := "按一次实际占用面积与每平方米适用税额相乘，保留精确分值。"
     scopeNote := "限适用一般计税方式的占用，不据此决定免减或加征，也不作征收舍入。"
     externalFacts := ["实际面积的非负分子和正分母、已经依法确定的每平方米正税额（分）。"] },
   fun units scale rate =>
     if scale = 0 ∨ rate = 0 then none else some (units * rate, scale)⟩

theorem charge_unavailable (u s r : Nat) :
    ordinaryCharge.expected u s r = none ↔ s = 0 ∨ r = 0 := by
  by_cases h : s = 0 ∨ r = 0 <;> simp only [ordinaryCharge, h, ite_true, ite_false] <;> simp

theorem exact_charge (u s r : Nat) (hs : 0 < s) (hr : 0 < r) :
    ordinaryCharge.expected u s r = some (u * r, s) := by
  simp [ordinaryCharge, Nat.ne_of_gt hs, Nat.ne_of_gt hr]

theorem proportional_area (u s r k : Nat) (hs : 0 < s) (hr : 0 < r) :
    ordinaryCharge.expected (k * u) s r = some (k * (u * r), s) := by
  rw [exact_charge _ _ _ hs hr, Nat.mul_assoc]

/-- 人均亩数 n / d，返回上下限（分/平方米）。 -/
@[legal_model] def localBand : LegalModel (Nat → Nat → Option (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 4, "1"⟩,
        "耕地占用税的税额如下："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 4, "1.1"⟩,
        "（一）人均耕地不超过一亩的地区（以县、自治县、不设区的市、市辖区为单位，下同），每平方米为十元至五十元；"⟩, .relatedProvision, "一亩以内的地区及统计单位。"⟩,
       ⟨⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 4, "1.2"⟩,
        "（二）人均耕地超过一亩但不超过二亩的地区，每平方米为八元至四十元；"⟩, .relatedProvision, "超过一亩至二亩。"⟩,
       ⟨⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 4, "1.3"⟩,
        "（三）人均耕地超过二亩但不超过三亩的地区，每平方米为六元至三十元；"⟩, .relatedProvision, "超过二亩至三亩。"⟩,
       ⟨⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 4, "1.4"⟩,
        "（四）人均耕地超过三亩的地区，每平方米为五元至二十五元。"⟩, .relatedProvision, "超过三亩。"⟩]
     conclusion := "每档上界属于本档，税额幅度以分表示。"
     scopeNote := "按县、自治县、不设区的市、市辖区为单位，第2款省级确定程序与平均税额底线由 `provincialRateAdoption` 另核。"
     externalFacts := ["本地区人均耕地亩数的非负分子和正分母。"] },
   fun n d =>
     if d = 0 then none
     else if n ≤ d then some (1000, 5000)
     else if n ≤ 2*d then some (800, 4000)
     else if n ≤ 3*d then some (600, 3000)
     else some (500, 2500)⟩

theorem band_unavailable (n d : Nat) :
    localBand.expected n d = none ↔ d = 0 := by
  simp only [localBand]
  (repeat' split) <;> simp_all

theorem band_boundaries (d : Nat) (hd : 0 < d) :
    localBand.expected d d = some (1000, 5000) ∧
    localBand.expected (2*d) d = some (800, 4000) ∧
    localBand.expected (3*d) d = some (600, 3000) := by
  have h : ¬ 2*d ≤ d := by omega
  have k : ¬ 3*d ≤ 2*d := by omega
  have l : ¬ 3*d ≤ d := by omega
  simp [localBand, Nat.ne_of_gt hd, h, k, l]

theorem above_three (n d : Nat) (hd : 0 < d) (hn : 3*d < n) :
    localBand.expected n d = some (500, 2500) := by
  have h : ¬ n ≤ d := by omega
  have k : ¬ n ≤ 2*d := by omega
  simp [localBand, Nat.ne_of_gt hd, h, k, Nat.not_le_of_gt hn]

/-- 第4条第2款：省级适用税额确定程序与平均税额底线核验结果。 -/
@[legal_model] structure ProvincialAdoptionOutcome where
  /-- 省级人民政府在前款幅度内提出、报同级人大常委会决定并报全国人大常委会和国务院备案是否齐备 -/
  procedureComplete : FactStatus
  /-- 省级适用税额平均水平是否不低于附表规定平均税额 -/
  averageMeetsFloor : FactStatus
  /-- 程序与平均税额底线是否同时满足第4条第2款要求 -/
  adoptionCompliant : FactStatus

/-- 第4条第2款：省级适用税额提出、决定、备案与附表平均税额底线核验。
`avgRate` 与 `tableFloor` 均以分/平方米计；`tableFloor = 0` 属非法输入返回 `none`。 -/
@[legal_model] def provincialRateAdoption :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Nat →
      Option ProvincialAdoptionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 4, "2"⟩,
        "各地区耕地占用税的适用税额，由省、自治区、直辖市人民政府根据人均耕地面积和经济发展等情况，在前款规定的税额幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。各省、自治区、直辖市耕地占用税适用税额的平均水平，不得低于本法所附《各省、自治区、直辖市耕地占用税平均税额表》规定的平均税额。"⟩
     methods := [.literal]
     conclusion := "各地区适用税额须经省级人民政府在法定幅度内提出、同级人大常委会决定、报全国人大常委会和国务院备案，且全省平均水平不得低于附表规定的平均税额。"
     scopeNote := "不替代附表各省具体数额查表，亦不判定缺备案的效力后果；附表底线为零时失败关闭。"
     externalFacts := ["是否由省级人民政府在法定幅度内提出", "是否报同级人大常委会决定",
       "是否报全国人大常委会和国务院备案", "省级适用税额平均水平（分/平方米）",
       "附表规定的该省平均税额底线（分/平方米）"] },
   fun proposedWithinBand scDecided filedBoth avgRate tableFloor =>
     if tableFloor = 0 then none
     else
       let proc := (proposedWithinBand.and scDecided).and filedBoth
       let floorOk : FactStatus := if tableFloor ≤ avgRate then .established else .negated
       some {
         procedureComplete := proc
         averageMeetsFloor := floorOk
         adoptionCompliant := proc.and floorOk }⟩

theorem provincialRateAdoption_unavailable
    (p d f : FactStatus) (avg floor : Nat) :
    provincialRateAdoption.expected p d f avg floor = none ↔ floor = 0 := by
  by_cases h : floor = 0 <;> simp [provincialRateAdoption, h]

theorem provincialRateAdoption_compliant_iff
    (p d f : FactStatus) (avg floor : Nat) (hf : 0 < floor) :
    (provincialRateAdoption.expected p d f avg floor).map (·.adoptionCompliant) =
        some .established ↔
      p = .established ∧ d = .established ∧ f = .established ∧ floor ≤ avg := by
  have hne : floor ≠ 0 := Nat.ne_of_gt hf
  by_cases hle : floor ≤ avg
  · simp only [provincialRateAdoption, hne, ite_false, hle, ite_true, Option.map_some, Option.some.injEq]
    cases p <;> cases d <;> cases f <;> simp [FactStatus.and]
  · simp only [provincialRateAdoption, hne, ite_false, hle, Option.map_some, Option.some.injEq]
    cases p <;> cases d <;> cases f <;> simp [FactStatus.and]

theorem provincialRateAdoption_below_floor_negated
    (p d f : FactStatus) (avg floor : Nat) (hf : 0 < floor) (hlow : avg < floor) :
    (provincialRateAdoption.expected p d f avg floor).map (·.adoptionCompliant) =
      some .negated := by
  have hne : floor ≠ 0 := Nat.ne_of_gt hf
  have hnotle : ¬ floor ≤ avg := Nat.not_le_of_gt hlow
  simp only [provincialRateAdoption, hne, ite_false, hnotle, Option.map_some, Option.some.injEq]
  cases p <;> cases d <;> cases f <;> rfl

theorem provincialRateAdoption_procedure_undetermined
    (avg floor : Nat) (hf : 0 < floor) (hle : floor ≤ avg) :
    provincialRateAdoption.expected .established .established .undetermined avg floor =
      some { procedureComplete := .undetermined, averageMeetsFloor := .established,
             adoptionCompliant := .undetermined } := by
  simp [provincialRateAdoption, Nat.ne_of_gt hf, hle, FactStatus.and]

/-- delta 为拟增加的税额（分），只检查实际增加的提案。 -/
@[legal_model] def uplift :
    LegalModel (Nat → Nat → Nat → Nat → Option Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 5, "1"⟩,
        "在人均耕地低于零点五亩的地区，省、自治区、直辖市可以根据当地经济发展情况，适当提高耕地占用税的适用税额，但提高的部分不得超过本法第四条第二款确定的适用税额的百分之五十。具体适用税额按照本法第四条第二款规定的程序确定。"⟩
     methods := [.literal]
     conclusion := "上调要求人均严格低于半亩，增加部分至多为第四条第二款基准的一半。"
     scopeNote := "只检查正增加额，不推定地方必须上调。零分母或缺少正基准时停止。"
     externalFacts := ["人均亩数分子和分母、第四条第二款税额、拟增加额，金额均按每平方米分值输入。"] },
   fun n d base delta =>
     if d = 0 ∨ base = 0 then none
     else some (decide (2*n < d ∧ 0 < delta ∧ 2*delta ≤ base))⟩

theorem uplift_unavailable (n d b x : Nat) :
    uplift.expected n d b x = none ↔ d = 0 ∨ b = 0 := by
  simp only [uplift]
  split <;> simp_all

theorem uplift_iff (n d b x : Nat) (hd : 0 < d) (hb : 0 < b) :
    uplift.expected n d b x = some true ↔
      2*n < d ∧ 0 < x ∧ 2*x ≤ b := by
  simp [uplift, Nat.ne_of_gt hd, Nat.ne_of_gt hb]

theorem half_mu_excluded (n b x : Nat) (hn : 0 < n) (hb : 0 < b) :
    uplift.expected n (2*n) b x = some false := by
  simp [uplift, Nat.ne_of_gt hb]
  omega

theorem uplift_cap (n d x : Nat) (h : 2*n < d) (hx : 0 < x) :
    uplift.expected n d (2*x) x = some true ∧
    uplift.expected n d (2*x) (x+1) = some false := by
  have hd : 0 < d := by omega
  have hl : ¬ 2*(x+1) ≤ 2*x := by omega
  simp [uplift, Nat.ne_of_gt hd, h, hx, hl]
  omega

/-- 仅限农村居民经批准搬迁、标准以内新建自用住宅，无其他全免依据。 -/
@[legal_model] def relocation :
    LegalModel (Nat → Nat → Nat × Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 7, "3"⟩,
        "农村居民在规定用地标准以内占用耕地新建自用住宅，按照当地适用税额减半征收耕地占用税；其中农村居民经批准搬迁，新建自用住宅占用耕地不超过原宅基地面积的部分，免征耕地占用税。"⟩
     methods := [.literal]
     conclusion := "按原宅基地面积封顶免征，超出部分适用减半规则。"
     scopeNote := "返回免征面积与减半面积。两者同用一项已核实的正面积单位，不计算最终税额。"
     externalFacts := ["批准搬迁、农村居民身份、自用新房、符合用地标准、未适用其他全免。",
                       "本次占用耕地面积、原宅基地面积。"] },
   fun occupied former => (min occupied former, occupied - former)⟩

theorem relocation_partition (a f : Nat) :
    (relocation.expected a f).1 + (relocation.expected a f).2 = a := by
  simp only [relocation]
  omega

theorem relocation_full_iff (a f : Nat) :
    relocation.expected a f = (a, 0) ↔ a ≤ f := by
  simp only [relocation, Prod.mk.injEq]
  omega

theorem relocation_excess (a f : Nat) (h : f < a) :
    relocation.expected a f = (f, a-f) ∧ 0 < (relocation.expected a f).2 := by
  simp [relocation, Nat.min_eq_right (Nat.le_of_lt h), Nat.sub_pos_of_lt h]

example : relocation.expected 101 100 = (100, 1) := rfl

@[legal_model] def supplemental :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 8, "1"⟩,
        "依照本法第七条第一款、第二款规定免征或者减征耕地占用税后，纳税人改变原占地用途，不再属于免征或者减征耕地占用税情形的，应当按照当地适用税额补缴耕地占用税。"⟩
     methods := [.literal]
     conclusion := "原按第七条前两款获得优惠，改变用途且优惠条件消失，才触发本条补缴。"
     scopeNote := "只判定第八条触发条件，不外推至第三款安置情形，不核差额。"
     externalFacts := ["原按第七条第一款或第二款享受免减、原用途改变、改变后仍属免减情形。"] },
   fun prior changed retained => prior.and (changed.and retained.not)⟩

theorem supplemental_iff (p c r : FactStatus) :
    supplemental.expected p c r = .established ↔
      p = .established ∧ c = .established ∧ r = .negated := by
  cases r <;> simp [supplemental, FactStatus.and_eq_established_iff, FactStatus.not]

theorem changed_use_pending :
    supplemental.expected .established .established .undetermined = .undetermined ∧
    supplemental.expected .established .established .established = .negated := by decide

/-- 第12条第1款明列的其他农用地类别（含开放兜底“其他农用地”）。 -/
@[legal_model, legal_non_action] inductive OtherAgLandCategory where
  | garden
  | forest
  | grassland
  | farmlandWaterUseLand
  | aquacultureWater
  | fisheryTidalFlat
  | otherAgLand
  deriving DecidableEq, Repr

@[legal_model] def otherAgLandCategories : LegalModel (List OtherAgLandCategory) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 12, "1"⟩,
        "占用园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂以及其他农用地建设建筑物、构筑物或者从事非农业建设的，依照本法的规定缴纳耕地占用税。"⟩
     methods := [.literal]
     conclusion := "第12条第1款将园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂以及其他农用地纳入非农业建设征税范围。"
     scopeNote := "“其他农用地”作为开放兜底类别保留，具体地类归属由外部事实核定。" },
   [.garden, .forest, .grassland, .farmlandWaterUseLand,
    .aquacultureWater, .fisheryTidalFlat, .otherAgLand]⟩

@[legal_model] def otherAgLandCategoriesMapping :
    LegalModel.EnumerationMapping otherAgLandCategories :=
  otherAgLandCategories.mapAtoms [
    ("园地", .garden),
    ("林地", .forest),
    ("草地", .grassland),
    ("农田水利用地", .farmlandWaterUseLand),
    ("养殖水面", .aquacultureWater),
    ("渔业水域滩涂", .fisheryTidalFlat),
    ("其他农用地", .otherAgLand)]

theorem otherAgLandCategories_count :
    otherAgLandCategories.expected.length = 7 := rfl

/-- 第12条第1、3款：占用其他农用地纳税与直接为农业生产服务的生产设施不缴税门控。 -/
@[legal_model] def otherAgLandPayable :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 12, "1"⟩,
        "占用园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂以及其他农用地建设建筑物、构筑物或者从事非农业建设的，依照本法的规定缴纳耕地占用税。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 12, "3"⟩,
          "占用本条第一款规定的农用地建设直接为农业生产服务的生产设施的，不缴纳耕地占用税。"⟩,
         .relatedProvision, "建设直接为农业生产服务的生产设施不缴纳耕地占用税。"⟩]
     methods := [.literal]
     conclusion := "占用第12条第1款所列其他农用地建设建筑物、构筑物或从事非农业建设且不属于直接为农业生产服务的生产设施时应缴纳耕地占用税；建设直接为农业生产服务的生产设施的恒定不缴纳。"
     scopeNote := "仅判定第12条第1、3款的纳税与不缴纳门控；适用税额降幅上限由 `otherLandReduction` 另核。"
     externalFacts := ["是否占用第12条第1款所列农用地", "是否建设建筑物、构筑物或者从事非农业建设",
       "是否建设直接为农业生产服务的生产设施"] },
   fun otherAgLand nonAgBuild directAgFacility =>
     (otherAgLand.and nonAgBuild).and directAgFacility.not⟩

theorem otherAgLandPayable_iff (a b c : FactStatus) :
    otherAgLandPayable.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem otherAgLandPayable_negated_iff (a b c : FactStatus) :
    otherAgLandPayable.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem direct_ag_facility_not_payable (a b : FactStatus) :
    otherAgLandPayable.expected a b .established = .negated := by
  cases a <;> cases b <;> rfl

theorem otherAgLandPayable_undetermined_propagates :
    otherAgLandPayable.expected .established .established .undetermined = .undetermined ∧
    otherAgLandPayable.expected .undetermined .established .negated = .undetermined ∧
    otherAgLandPayable.expected .established .undetermined .negated = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 其他农用地以第四条第二款为基准，不能把第五条的上调额加入该基准。 -/
@[legal_model] def otherLandReduction : LegalModel (Nat → Nat → Option Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 12, "2"⟩,
        "占用前款规定的农用地的，适用税额可以适当低于本地区按照本法第四条第二款确定的适用税额，但降低的部分不得超过百分之五十。具体适用税额由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"⟩
     methods := [.literal]
     conclusion := "其他应税农用地的正降低额不得超过第四条第二款当地适用税额的半数。"
     scopeNote := "只核降幅。限第一款规定的其他农用地，排除第三款不缴税情形，未核地方程序。"
     externalFacts := ["第四条第二款原税额及拟降低额，均以每平方米分值计。"] },
   fun base delta =>
     if base = 0 then none else some (decide (0 < delta ∧ 2*delta ≤ base))⟩

theorem reduction_unavailable (b x : Nat) :
    otherLandReduction.expected b x = none ↔ b = 0 := by
  simp only [otherLandReduction]
  split <;> simp_all

theorem reduction_limits (b x : Nat) (hb : 0 < b) :
    otherLandReduction.expected b x = some true ↔ 0 < x ∧ 2*x ≤ b := by
  simp [otherLandReduction, Nat.ne_of_gt hb]

theorem wrong_basis (x : Nat) (hx : 0 < x) :
    otherLandReduction.expected (4*x) (3*x) = some false ∧
    otherLandReduction.expected (6*x) (3*x) = some true := by
  have h : ¬ 2*(3*x) ≤ 4*x := by omega
  have k : 2*(3*x) ≤ 6*x := by omega
  simp [otherLandReduction, h, k, hx]
  omega

/-! ## 逐条机器核验投影（第3、4、5、7第3款、8、12条） -/

/-- 本模块逐条 NormVerify 规范条款与官方原文单元标识。 -/
@[legal_model, legal_non_action] inductive LocalRatesNormClause where
  | art3p1TaxBaseAndFormula
  | art4p1RateTableIntro
  | art4p1Band1Text
  | art4p1Band2Text
  | art4p1Band3Text
  | art4p1Band4Text
  | art4p2DeterminationProcedure
  | art4p2AverageFloorText
  | art5p1LowPerCapitaUplift
  | art5p1ProcedureCrossRefText
  | art7p3RuralHousingHalfAndRelocation
  | art8p1ChangeOfUseBackTax
  | art12p1OtherAgLandTaxable
  | art12p2OtherAgLandReducedRate
  | art12p3DirectAgFacilityExemption
  deriving DecidableEq, Repr

@[legal_model] def art3p1Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 3) "1"
    "耕地占用税以纳税人实际占用的耕地面积为计税依据，按照规定的适用税额一次性征收，应纳税额为纳税人实际占用的耕地面积（平方米）乘以适用税额。").literalModel
    "以实际占用耕地面积为计税依据，按适用税额一次性计征。"
    "仅核对第3条第1款。"
    [.art3p1TaxBaseAndFormula]

@[legal_model] def art3p1Mapping : LegalModel.EnumerationMapping art3p1Model :=
  art3p1Model.mapSingleExplicit
    "耕地占用税以纳税人实际占用的耕地面积为计税依据，按照规定的适用税额一次性征收，应纳税额为纳税人实际占用的耕地面积（平方米）乘以适用税额。"
    [.art3p1TaxBaseAndFormula]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1Model :=
  art3p1Mapping.statement .duty "纳税人"
    (decode := art3p1Mapping.decodeExact
      "以实际占用的耕地面积为计税依据，按照规定的适用税额一次性缴纳耕地占用税"
      "耕地占用税以纳税人实际占用的耕地面积为计税依据，按照规定的适用税额一次性征收，应纳税额为纳税人实际占用的耕地面积（平方米）乘以适用税额。")
    (prerequisites := ["占用耕地"])
    (quantityConstraint := some "应纳税额为纳税人实际占用的耕地面积（平方米）乘以适用税额")

@[legal_model] def art4p1IntroModel : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 4) "1"
    "耕地占用税的税额如下：").literalModel
    "第4条第1款统领句，引出按人均耕地分四档的税额幅度。"
    "仅核对第4条第1款统领句；上游 N 抽取未将四项子目编入引文，四项子目单独保留原文字符映射。"
    [.art4p1RateTableIntro]

@[legal_model] def art4p1IntroMapping : LegalModel.EnumerationMapping art4p1IntroModel :=
  art4p1IntroModel.mapSingleExplicit
    "耕地占用税的税额如下："
    [.art4p1RateTableIntro]

@[norm_projection] def art4p1IntroProjection : LegalModel.EnumerationProjection art4p1IntroModel :=
  art4p1IntroMapping.statement .composition "国家"
    (decode := art4p1IntroMapping.decodeExact
      "耕地占用税的税额标准按人均耕地面积分四档确定"
      "耕地占用税的税额如下：")
    (territorialScope := some "以县、自治县、不设区的市、市辖区为单位")
    (quantityConstraint := some "人均耕地不超过一亩：每平方米十元至五十元；超过一亩但不超过二亩：每平方米八元至四十元；超过二亩但不超过三亩：每平方米六元至三十元；超过三亩：每平方米五元至二十五元")

@[legal_model] def art4p1Item1Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 4) "1.1"
    "（一）人均耕地不超过一亩的地区（以县、自治县、不设区的市、市辖区为单位，下同），每平方米为十元至五十元；").literalModel
    "第4条第1款第1项：人均耕地不超过一亩的地区每平方米十元至五十元。"
    "上游 N 抽取未将该项纳入 quote，保留原文逐字映射而不伪造投影。"
    [.art4p1Band1Text]

@[legal_model] def art4p1Item1Mapping : LegalModel.EnumerationMapping art4p1Item1Model :=
  art4p1Item1Model.mapSingleExplicit
    "（一）人均耕地不超过一亩的地区（以县、自治县、不设区的市、市辖区为单位，下同），每平方米为十元至五十元；"
    [.art4p1Band1Text]

@[legal_model] def art4p1Item2Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 4) "1.2"
    "（二）人均耕地超过一亩但不超过二亩的地区，每平方米为八元至四十元；").literalModel
    "第4条第1款第2项：人均耕地超过一亩但不超过二亩的地区每平方米八元至四十元。"
    "上游 N 抽取未将该项纳入 quote，保留原文逐字映射而不伪造投影。"
    [.art4p1Band2Text]

@[legal_model] def art4p1Item2Mapping : LegalModel.EnumerationMapping art4p1Item2Model :=
  art4p1Item2Model.mapSingleExplicit
    "（二）人均耕地超过一亩但不超过二亩的地区，每平方米为八元至四十元；"
    [.art4p1Band2Text]

@[legal_model] def art4p1Item3Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 4) "1.3"
    "（三）人均耕地超过二亩但不超过三亩的地区，每平方米为六元至三十元；").literalModel
    "第4条第1款第3项：人均耕地超过二亩但不超过三亩的地区每平方米六元至三十元。"
    "上游 N 抽取未将该项纳入 quote，保留原文逐字映射而不伪造投影。"
    [.art4p1Band3Text]

@[legal_model] def art4p1Item3Mapping : LegalModel.EnumerationMapping art4p1Item3Model :=
  art4p1Item3Model.mapSingleExplicit
    "（三）人均耕地超过二亩但不超过三亩的地区，每平方米为六元至三十元；"
    [.art4p1Band3Text]

@[legal_model] def art4p1Item4Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 4) "1.4"
    "（四）人均耕地超过三亩的地区，每平方米为五元至二十五元。").literalModel
    "第4条第1款第4项：人均耕地超过三亩的地区每平方米五元至二十五元。"
    "上游 N 抽取未将该项纳入 quote，保留原文逐字映射而不伪造投影。"
    [.art4p1Band4Text]

@[legal_model] def art4p1Item4Mapping : LegalModel.EnumerationMapping art4p1Item4Model :=
  art4p1Item4Model.mapSingleExplicit
    "（四）人均耕地超过三亩的地区，每平方米为五元至二十五元。"
    [.art4p1Band4Text]

@[legal_model] def art4p2ProcModel : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 4) "2"
    "各地区耕地占用税的适用税额，由省、自治区、直辖市人民政府根据人均耕地面积和经济发展等情况，在前款规定的税额幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。").literalModel
    "省级人民政府提出适用税额、同级人大常委会决定并报全国人大常委会和国务院备案。"
    "仅核对第4条第2款首句；末句平均税额底线由上游 N 摘要入 amt，原文末句单独保留逐字映射。"
    [.art4p2DeterminationProcedure]

@[legal_model] def art4p2ProcMapping : LegalModel.EnumerationMapping art4p2ProcModel :=
  art4p2ProcModel.mapSingleExplicit
    "各地区耕地占用税的适用税额，由省、自治区、直辖市人民政府根据人均耕地面积和经济发展等情况，在前款规定的税额幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"
    [.art4p2DeterminationProcedure]

@[norm_projection] def art4p2ProcProjection : LegalModel.EnumerationProjection art4p2ProcModel :=
  art4p2ProcMapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := art4p2ProcMapping.decodeExact
      "提出适用税额，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案"
      "各地区耕地占用税的适用税额，由省、自治区、直辖市人民政府根据人均耕地面积和经济发展等情况，在前款规定的税额幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。")
    (prerequisites := ["根据人均耕地面积和经济发展等情况"])
    (quantityConstraint := some "平均税额不得低于本法所附《各省、自治区、直辖市耕地占用税平均税额表》规定的平均税额")

@[legal_model] def art4p2FloorModel : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 4) "2"
    "各省、自治区、直辖市耕地占用税适用税额的平均水平，不得低于本法所附《各省、自治区、直辖市耕地占用税平均税额表》规定的平均税额。").literalModel
    "省级耕地占用税适用税额平均水平不得低于附表规定平均税额。"
    "上游 N 抽取未将第4条第2款末句纳入 quote，保留原文逐字映射而不伪造投影。"
    [.art4p2AverageFloorText]

@[legal_model] def art4p2FloorMapping : LegalModel.EnumerationMapping art4p2FloorModel :=
  art4p2FloorModel.mapSingleExplicit
    "各省、自治区、直辖市耕地占用税适用税额的平均水平，不得低于本法所附《各省、自治区、直辖市耕地占用税平均税额表》规定的平均税额。"
    [.art4p2AverageFloorText]

@[legal_model] def art5p1UpliftModel : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 5) "1"
    "在人均耕地低于零点五亩的地区，省、自治区、直辖市可以根据当地经济发展情况，适当提高耕地占用税的适用税额，但提高的部分不得超过本法第四条第二款确定的适用税额的百分之五十。").literalModel
    "人均耕地低于零点五亩的地区，省级可适当提高适用税额，提高部分不得超过百分之五十。"
    "仅核对第5条第1款首句；末句程序转致由上游 N 遗漏，单独保留逐字映射。"
    [.art5p1LowPerCapitaUplift]

@[legal_model] def art5p1UpliftMapping : LegalModel.EnumerationMapping art5p1UpliftModel :=
  art5p1UpliftModel.mapSingleExplicit
    "在人均耕地低于零点五亩的地区，省、自治区、直辖市可以根据当地经济发展情况，适当提高耕地占用税的适用税额，但提高的部分不得超过本法第四条第二款确定的适用税额的百分之五十。"
    [.art5p1LowPerCapitaUplift]

@[norm_projection] def art5p1UpliftProjection : LegalModel.EnumerationProjection art5p1UpliftModel :=
  art5p1UpliftMapping.statement .authority "省、自治区、直辖市"
    (decode := art5p1UpliftMapping.decodeExact
      "适当提高耕地占用税的适用税额"
      "在人均耕地低于零点五亩的地区，省、自治区、直辖市可以根据当地经济发展情况，适当提高耕地占用税的适用税额，但提高的部分不得超过本法第四条第二款确定的适用税额的百分之五十。")
    (prerequisites := ["在人均耕地低于零点五亩的地区", "根据当地经济发展情况"])
    (quantityConstraint := some "提高的部分不得超过本法第四条第二款确定的适用税额的百分之五十")

@[legal_model] def art5p1ProcModel : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 5) "1"
    "具体适用税额按照本法第四条第二款规定的程序确定。").literalModel
    "第5条提高后的具体适用税额须按照第4条第2款程序确定。"
    "上游 N 抽取未将第5条末句纳入 quote，保留原文逐字映射而不伪造投影。"
    [.art5p1ProcedureCrossRefText]

@[legal_model] def art5p1ProcMapping : LegalModel.EnumerationMapping art5p1ProcModel :=
  art5p1ProcModel.mapSingleExplicit
    "具体适用税额按照本法第四条第二款规定的程序确定。"
    [.art5p1ProcedureCrossRefText]

@[legal_model] def art7p3Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 7) "3"
    "农村居民在规定用地标准以内占用耕地新建自用住宅，按照当地适用税额减半征收耕地占用税；其中农村居民经批准搬迁，新建自用住宅占用耕地不超过原宅基地面积的部分，免征耕地占用税。").literalModel
    "农村居民在规定用地标准以内占用耕地新建自用住宅减半征收，经批准搬迁不超过原宅基地面积部分免征。"
    "仅核对第7条第3款。"
    [.art7p3RuralHousingHalfAndRelocation]

@[legal_model] def art7p3Mapping : LegalModel.EnumerationMapping art7p3Model :=
  art7p3Model.mapSingleExplicit
    "农村居民在规定用地标准以内占用耕地新建自用住宅，按照当地适用税额减半征收耕地占用税；其中农村居民经批准搬迁，新建自用住宅占用耕地不超过原宅基地面积的部分，免征耕地占用税。"
    [.art7p3RuralHousingHalfAndRelocation]

@[norm_projection] def art7p3Projection : LegalModel.EnumerationProjection art7p3Model :=
  art7p3Mapping.statement .exemption "农村居民"
    (decode := art7p3Mapping.decodeExact
      "按照当地适用税额减半征收耕地占用税；其中农村居民经批准搬迁，新建自用住宅占用耕地不超过原宅基地面积的部分，免征耕地占用税"
      "农村居民在规定用地标准以内占用耕地新建自用住宅，按照当地适用税额减半征收耕地占用税；其中农村居民经批准搬迁，新建自用住宅占用耕地不超过原宅基地面积的部分，免征耕地占用税。")
    (prerequisites := ["在规定用地标准以内占用耕地新建自用住宅"])
    (quantityConstraint := some "减半征收；免征")

@[legal_model] def art8p1Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 8) "1"
    "依照本法第七条第一款、第二款规定免征或者减征耕地占用税后，纳税人改变原占地用途，不再属于免征或者减征耕地占用税情形的，应当按照当地适用税额补缴耕地占用税。").literalModel
    "依第7条第1、2款免减税后改变原占地用途且不再属于免减情形的，应按当地适用税额补缴。"
    "仅核对第8条第1款。"
    [.art8p1ChangeOfUseBackTax]

@[legal_model] def art8p1Mapping : LegalModel.EnumerationMapping art8p1Model :=
  art8p1Model.mapSingleExplicit
    "依照本法第七条第一款、第二款规定免征或者减征耕地占用税后，纳税人改变原占地用途，不再属于免征或者减征耕地占用税情形的，应当按照当地适用税额补缴耕地占用税。"
    [.art8p1ChangeOfUseBackTax]

@[norm_projection] def art8p1Projection : LegalModel.EnumerationProjection art8p1Model :=
  art8p1Mapping.statement .duty "纳税人"
    (decode := art8p1Mapping.decodeExact
      "按照当地适用税额补缴耕地占用税"
      "依照本法第七条第一款、第二款规定免征或者减征耕地占用税后，纳税人改变原占地用途，不再属于免征或者减征耕地占用税情形的，应当按照当地适用税额补缴耕地占用税。")
    (prerequisites := ["依照本法第七条第一款、第二款规定免征或者减征耕地占用税后，改变原占地用途，不再属于免征或者减征耕地占用税情形"])

@[legal_model] def art12p1Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 12) "1"
    "占用园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂以及其他农用地建设建筑物、构筑物或者从事非农业建设的，依照本法的规定缴纳耕地占用税。").literalModel
    "占用其他农用地建设建筑物、构筑物或者从事非农业建设的，依照本法缴纳耕地占用税。"
    "仅核对第12条第1款。"
    [.art12p1OtherAgLandTaxable]

@[legal_model] def art12p1Mapping : LegalModel.EnumerationMapping art12p1Model :=
  art12p1Model.mapSingleExplicit
    "占用园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂以及其他农用地建设建筑物、构筑物或者从事非农业建设的，依照本法的规定缴纳耕地占用税。"
    [.art12p1OtherAgLandTaxable]

@[norm_projection] def art12p1Projection : LegalModel.EnumerationProjection art12p1Model :=
  art12p1Mapping.statement .duty
    "占用园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂以及其他农用地建设建筑物、构筑物或者从事非农业建设的单位和个人"
    (decode := art12p1Mapping.decodeExact
      "缴纳耕地占用税"
      "占用园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂以及其他农用地建设建筑物、构筑物或者从事非农业建设的，依照本法的规定缴纳耕地占用税。")
    (prerequisites := ["占用园地、林地、草地、农田水利用地、养殖水面、渔业水域滩涂以及其他农用地建设建筑物、构筑物或者从事非农业建设"])

@[legal_model] def art12p2Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 12) "2"
    "占用前款规定的农用地的，适用税额可以适当低于本地区按照本法第四条第二款确定的适用税额，但降低的部分不得超过百分之五十。具体适用税额由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。").literalModel
    "占用其他农用地适用税额可适当低于第4条第2款当地适用税额但降幅不得超过百分之五十，具体税额按省级程序确定并备案。"
    "仅核对第12条第2款。"
    [.art12p2OtherAgLandReducedRate]

@[legal_model] def art12p2Mapping : LegalModel.EnumerationMapping art12p2Model :=
  art12p2Model.mapSingleExplicit
    "占用前款规定的农用地的，适用税额可以适当低于本地区按照本法第四条第二款确定的适用税额，但降低的部分不得超过百分之五十。具体适用税额由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"
    [.art12p2OtherAgLandReducedRate]

@[norm_projection] def art12p2Projection : LegalModel.EnumerationProjection art12p2Model :=
  art12p2Mapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := art12p2Mapping.decodeExact
      "提出具体适用税额，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案"
      "占用前款规定的农用地的，适用税额可以适当低于本地区按照本法第四条第二款确定的适用税额，但降低的部分不得超过百分之五十。具体适用税额由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。")
    (prerequisites := ["占用前款规定的农用地"])
    (quantityConstraint := some "适用税额可以适当低于本地区按照本法第四条第二款确定的适用税额，但降低的部分不得超过百分之五十")

@[legal_model] def art12p3Model : LegalModel (List LocalRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 12) "3"
    "占用本条第一款规定的农用地建设直接为农业生产服务的生产设施的，不缴纳耕地占用税。").literalModel
    "占用第12条第1款农用地建设直接为农业生产服务的生产设施的，不缴纳耕地占用税。"
    "仅核对第12条第3款。"
    [.art12p3DirectAgFacilityExemption]

@[legal_model] def art12p3Mapping : LegalModel.EnumerationMapping art12p3Model :=
  art12p3Model.mapSingleExplicit
    "占用本条第一款规定的农用地建设直接为农业生产服务的生产设施的，不缴纳耕地占用税。"
    [.art12p3DirectAgFacilityExemption]

@[norm_projection] def art12p3Projection : LegalModel.EnumerationProjection art12p3Model :=
  art12p3Mapping.statement .exemption
    "占用本条第一款规定的农用地建设直接为农业生产服务的生产设施的单位和个人"
    (decode := art12p3Mapping.decodeExact
      "不缴纳耕地占用税"
      "占用本条第一款规定的农用地建设直接为农业生产服务的生产设施的，不缴纳耕地占用税。")
    (prerequisites := ["占用本条第一款规定的农用地建设直接为农业生产服务的生产设施"])

end CnLaw.Semantics.Economic.FarmlandOccupation.LocalRates
