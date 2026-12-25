import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.FoodSplitQuantity

/-!
# 食品价款十倍请求的基数与跨次审查
法释〔2024〕9号，2024-08-21 公布，依第19条自次日施行。
https://www.court.gov.cn/zixun/xiangqing/440841.html

按一个购买者的一次购买或经认定的短期购买记录核算。各笔已去重、已起诉且各归属一诉，
被请求主体、食品、诉讼身份和数量均已查清。以一笔为定位，本诉同组各笔均全额主张。
列表位置区分交易，字段相同也可为不同购买。同组各笔明知证明状态一致，混合认知阶段须另审。经营者自身明知与购买者明知分开核实。
-/

namespace CnLaw.Semantics.FoodPurchaseBasis
open CnLaw CnLaw.Organization

/-- 被请求主体按实际身份编号，不以销售门店替代。数量用相同最小单位，实付为该笔合计分。 -/
@[legal_model] structure Purchase where
  defendant : Nat
  food : Nat
  suit : Nat
  units : Nat
  positive : 0 < units
  paidFen : Option Nat

/-- 缺失任一笔实付即保留缺口。零分记录与金额未查明不同。 -/
@[legal_model] def totalFen : List Purchase → Option Nat
  | [] => some 0
  | p :: ps => do return (← p.paidFen) + (← totalFen ps)

/-- 分笔计赔的合计要求与多诉审查可同时触发。限量仅用于本诉。 -/
@[legal_model] structure Review where
  claimed : Nat
  within : Option Nat
  combine : FactStatus
  otherSuit : Bool
  deriving DecidableEq

/-- 未进入第1条路径只表示此条前提明确不具备。待核与金额缺失分别标识。 -/
@[legal_model, legal_non_action] inductive Basis where
  | pending
  | outsideOrdinary
  | actual (baseFen : Option Nat)
  | reasonable (review : Review)
  deriving DecidableEq

attribute [legal_auxiliary "明知证明或必要的生活消费事实尚待核实，解释未明列此审查进度"] Basis.pending
attribute [legal_auxiliary "无明知证明且生活消费前提不成立，仅标记第1条范围外，不推断其他请求的结果"] Basis.outsideOrdinary

/-- 明知指已证明购买时明知仍买，否定指审查后无证据证明，待核指审查未结。
生活消费指个人或家庭生活需要。分笔指请求按每次购买金额分别计算。 -/
@[legal_model] structure Evidence where
  knowledgeProven : FactStatus
  household : FactStatus
  separate : FactStatus
  /-- 法院依个案裁量合理生活消费需要的范围和数量。此处只填本诉可计入的数量上限，
  与购买数量使用同一最小单位。未核定时留空，已核定为零时填零。 -/
  limit : Option Nat

@[legal_model] def assess (e : Evidence) (p : Purchase) (rest : List Purchase) : Basis :=
  let group := rest.filter fun r => r.defendant == p.defendant && r.food == p.food
  let others := group.filter fun r => r.suit == p.suit
  let current := p :: others
  match e.knowledgeProven with
  | .undetermined => .pending
  | .negated =>
    match e.household with
    | .established => .actual (totalFen current)
    | .undetermined => .pending
    | .negated => .outsideOrdinary
  | .established =>
    let qs := current.map Purchase.units
    .reasonable ⟨qs.sum, e.limit.map fun n => (FoodSplitQuantity.allocate n qs).sum,
      (FactStatus.ofBool (!others.isEmpty)).and e.separate,
      group.any fun r => r.suit != p.suit⟩

@[legal_source] def ordinary : LawSource.SourceText :=
  ⟨⟨.pending "spc-fashi-2024-9" "最高人民法院关于审理食品药品惩罚性赔偿纠纷案件适用法律若干问题的解释",
    "2024-08-21", 1, "2"⟩, "没有证据证明购买者明知所购买食品不符合食品安全标准仍然购买的，人民法院应当根据购买者请求以其实际支付价款为基数计算价款十倍的惩罚性赔偿金。"⟩

@[legal_model] def purchaseBasis : LegalModel (Evidence → Purchase → List Purchase → Basis) :=
  ⟨{ source := ordinary
     supporting := [
       ⟨ordinary.atPosition 1 "1" "购买者因个人或者家庭生活消费需要购买的食品不符合食品安全标准，购买后依照食品安全法第一百四十八条第二款规定请求生产者或者经营者支付惩罚性赔偿金的，人民法院依法予以支持。",
        .relatedProvision, "无明知证明路径须核实生活消费需要。"⟩,
       ⟨ordinary.atPosition 12 "1" "购买者明知所购买食品不符合食品安全标准，依照食品安全法第一百四十八条第二款规定请求生产者或者经营者支付价款十倍的惩罚性赔偿金的，人民法院应当在合理生活消费需要范围内依法支持购买者诉讼请求。",
        .relatedProvision, "明知时审查合理量。"⟩,
       ⟨ordinary.atPosition 12 "2" "人民法院可以综合保质期、普通消费者通常消费习惯等因素认定购买者合理生活消费需要的食品数量。",
        .relatedProvision, "合理量由法院综合认定。"⟩,
       ⟨ordinary.atPosition 12 "3" "生产者或者经营者主张购买者明知所购买食品不符合食品安全标准仍然购买索赔的，应当提供证据证明其主张。",
        .relatedProvision, "主张明知的生产者或经营者负举证责任。"⟩,
       ⟨ordinary.atPosition 13 "1" "购买者明知食品不符合食品安全标准，在短时间内多次购买，并依照食品安全法第一百四十八条第二款规定起诉请求同一生产者或者经营者按每次购买金额分别计算惩罚性赔偿金的，人民法院应当根据购买者多次购买相同食品的总数，在合理生活消费需要范围内依法支持其诉讼请求。",
        .relatedProvision, "分笔请求按相同食品总数审查。"⟩,
       ⟨ordinary.atPosition 14 "1" "购买者明知所购买食品不符合食品安全标准，在短时间内多次购买，并多次依照食品安全法第一百四十八条第二款规定就同一不符合食品安全标准的食品起诉请求同一生产者或者经营者支付惩罚性赔偿金的，人民法院应当在合理生活消费需要范围内依法支持其诉讼请求。",
        .relatedProvision, "另诉须同一食品和被请求主体。"⟩,
       ⟨ordinary.atPosition 14 "2" "人民法院可以综合保质期、普通消费者通常消费习惯、购买者的购买频次等因素认定购买者每次起诉的食品数量是否超出合理生活消费需要。",
        .relatedProvision, "保留逐诉判断，可考虑频次。"⟩,
       ⟨ordinary.atPosition 19 "1" "本解释自2024年8月22日起施行。",
        .relatedProvision, "施行日。"⟩,
       ⟨ordinary.atPosition 19 "2" "本解释施行后尚未终审的民事案件，适用本解释；本解释施行前已经终审，当事人申请再审或者按照审判监督程序决定再审的民事案件，不适用本解释。",
        .relatedProvision, "核对终审和再审状态。"⟩]
     methods := [.literal, .systematic]
     conclusion := "无明知证明且生活消费成立，合计本诉同组实付。明知已证，按本诉合理量核数，分别提示分笔合计与多诉审查。"
     scopeNote := "仅食品安全法第148条第2款价款十倍请求的基数审查，不决定异价取舍、保底或最终责任。"
     assumptions := ["同一购买者单次或短期，记录完整且不重，每笔只归入一诉，同组明知证明状态一致。"]
     externalFacts := ["第19条适用、食品不合标准及其余责任要件、排除无害不误导瑕疵及恶意造假。",
                       "主体、食品和诉讼同一性，明知证据、生活需要、分笔请求、逐诉合理量与各笔实付。"] },
   assess⟩

/-- 任意证据和交易记录均原样交给审查函数，包括购买者明知尚待核实的情形。 -/
theorem expected_eq_assess : purchaseBasis.expected = assess := by
  rfl

theorem missing_iff (ps : List Purchase) :
    totalFen ps = none ↔ ∃ r ∈ ps, r.paidFen = none := by
  induction ps with
  | nil => simp [totalFen]
  | cons r rs ih =>
    cases h : r.paidFen <;> simp [totalFen, h, ← ih] <;>
      cases totalFen rs <;> simp

theorem paid_sum (ps : List Purchase) (h : ∀ r ∈ ps, r.paidFen ≠ none) :
    totalFen ps = some (ps.map fun r => r.paidFen.getD 0).sum := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    cases hp : r.paidFen with
    | none => contradiction
    | some n => simp [totalFen, hp, ih (fun x hx => h x (by simp [hx]))]

theorem pending_iff (e : Evidence) (p : Purchase) (rs : List Purchase) :
    purchaseBasis.expected e p rs = .pending ↔ e.knowledgeProven = .undetermined ∨
      (e.knowledgeProven = .negated ∧ e.household = .undetermined) := by
  rcases e with ⟨k,h,s,n⟩
  cases k <;> cases h <;> simp [expected_eq_assess, assess]

theorem outside_iff (e : Evidence) (p : Purchase) (rs : List Purchase) :
    purchaseBasis.expected e p rs = .outsideOrdinary ↔
      e.knowledgeProven = .negated ∧ e.household = .negated := by
  rcases e with ⟨k,h,s,n⟩
  cases k <;> cases h <;> simp [expected_eq_assess, assess]

private theorem current_eq (p : Purchase) (rs : List Purchase) :
    ((rs.filter fun r => r.defendant == p.defendant && r.food == p.food).filter
      fun r => r.suit == p.suit) = (rs.filter fun r => decide
        (r.defendant = p.defendant ∧ r.food = p.food ∧ r.suit = p.suit)) := by
  rw [List.filter_filter]
  apply congrArg (fun f => rs.filter f)
  funext r
  apply Bool.eq_iff_iff.mpr
  simp [and_assoc, and_comm]

@[legal_auxiliary "任意布尔值取反后转为三值，与任意三值合取的真值表恒等式"]
private theorem combine_eq (x : Bool) (s : FactStatus) :
    (FactStatus.ofBool (!x)).and s = if x then .negated else s := by
  cases x <;> cases s <;> rfl

theorem actual_iff (e : Evidence) (p : Purchase) (rs : List Purchase) (a : Option Nat) :
    purchaseBasis.expected e p rs = .actual a ↔ e.knowledgeProven = .negated ∧ e.household = .established ∧
      totalFen (p :: rs.filter fun r => decide
        (r.defendant = p.defendant ∧ r.food = p.food ∧ r.suit = p.suit)) = a := by
  rcases e with ⟨k,h,s,n⟩
  cases k <;> cases h <;> simp only [expected_eq_assess, assess, current_eq] <;> simp

theorem reasonable_iff (e : Evidence) (p : Purchase) (rs : List Purchase) (v : Review) :
    let same := rs.filter fun r => decide
      (r.defendant = p.defendant ∧ r.food = p.food ∧ r.suit = p.suit)
    let q := p.units + (same.map Purchase.units).sum
    purchaseBasis.expected e p rs = .reasonable v ↔ e.knowledgeProven = .established ∧
      v.claimed = q ∧ v.within = e.limit.map (min q) ∧
      v.combine = (if same.isEmpty then .negated else e.separate) ∧
      (v.otherSuit = true ↔ ∃ r ∈ rs, r.defendant = p.defendant ∧ r.food = p.food ∧ r.suit ≠ p.suit) := by
  dsimp only
  rcases e with ⟨k,h,s,n⟩
  rcases v with ⟨c,w,b,o⟩
  cases k with
  | negated => cases h <;> simp [expected_eq_assess, assess]
  | undetermined => simp [expected_eq_assess, assess]
  | established =>
    simp only [expected_eq_assess, assess, current_eq, FoodSplitQuantity.allocated_total, combine_eq,
      List.map_cons, List.sum_cons, Basis.reasonable.injEq, Review.mk.injEq, true_and]
    refine and_congr eq_comm (and_congr eq_comm (and_congr eq_comm ?_))
    rw [Bool.eq_iff_iff]
    simp [and_assoc, iff_comm]

/-- 一笔实付提高一分，本诉实付基数恰增一分，任意合理量不介入。 -/
theorem cent_step (p : Purchase) (a b : Nat) (s : FactStatus) (n : Option Nat) :
    let e : Evidence := ⟨.negated, .established, s, n⟩
    let r := { p with paidFen := some b }
    purchaseBasis.expected e { p with paidFen := some a } [r] = .actual (some (a + b)) ∧
    purchaseBasis.expected e { p with paidFen := some (a + 1) } [r] = .actual (some (a + b + 1)) := by
  simp [expected_eq_assess, assess, totalFen, Nat.add_right_comm]

/-- 第三笔另诉：同时触发合计与逐诉审查。把另诉数量也加进本诉将严格高估请求量。 -/
theorem parallel_suits (p : Purchase) (r t : Purchase) (h : FactStatus) (n : Option Nat)
    (hr : r.defendant = p.defendant) (hf : r.food = p.food) (hs : r.suit = p.suit)
    (ht : t.defendant = p.defendant) (hg : t.food = p.food) (hd : t.suit ≠ p.suit) :
    let e : Evidence := ⟨.established, h, .established, n⟩
    let q := p.units + r.units
    purchaseBasis.expected e p [r,t] = .reasonable ⟨q, n.map (min q), .established, true⟩ ∧
    purchaseBasis.expected e p [r,t] ≠ .reasonable ⟨q + t.units, n.map (min q), .established, true⟩ := by
  dsimp only
  have hp := t.positive
  simp [reasonable_iff, hr, hf, hs, ht, hg, hd, Nat.ne_of_gt hp]

/-- 错把每笔都重新给足合理量，两笔各恰好满额时必然超计。 -/
theorem no_reset (p : Purchase) (h : FactStatus) :
    let e : Evidence := ⟨.established, h, .established, some p.units⟩
    purchaseBasis.expected e p [p] = .reasonable ⟨p.units + p.units, some p.units, .established, false⟩ ∧
    purchaseBasis.expected e p [p] ≠ .reasonable
      ⟨p.units + p.units, some (p.units + p.units), .established, false⟩ := by
  dsimp only
  have hp := p.positive
  simp [reasonable_iff, Nat.ne_of_gt hp]

/-- 他人被诉或食品不同，即使金额缺失或另案起诉，也不改变本组任一输出。 -/
theorem unrelated (e : Evidence) (p r : Purchase) (xs ys : List Purchase)
    (h : r.defendant ≠ p.defendant ∨ r.food ≠ p.food) :
    purchaseBasis.expected e p (xs ++ r :: ys) = purchaseBasis.expected e p (xs ++ ys) := by
  rcases h with hd | hf
  · simp [expected_eq_assess, assess, hd]
  · simp [expected_eq_assess, assess, hf]

/-- 无分笔可合时明确排除合计，分笔请求待核不妨碍这一判断。 -/
theorem single (p : Purchase) (s h : FactStatus) (n : Option Nat) :
    purchaseBasis.expected ⟨.established, h, s, n⟩ p [] =
      .reasonable ⟨p.units, n.map (min p.units), .negated, false⟩ := by
  simp [reasonable_iff]

/-- 两次各一件。仅凭核入一件的结果无法恢复异价时所选一件的实付。
两种取件顺序只作算术对照，不赋予任何顺序法律效力。 -/
theorem unequal_prices (d f i a b : Nat) (h : a < b) :
    let x : Purchase := ⟨d, f, i, 1, by decide, some a⟩
    let y : Purchase := ⟨d, f, i, 1, by decide, some b⟩
    let known : Evidence := ⟨.established, .undetermined, .established, some 1⟩
    let ordinaryCase : Evidence := ⟨.negated, .established, .established, some 1⟩
    purchaseBasis.expected ordinaryCase x [y] = .actual (some (a + b)) ∧
    purchaseBasis.expected known x [y] = .reasonable ⟨2, some 1, .established, false⟩ ∧
    purchaseBasis.expected known y [x] = purchaseBasis.expected known x [y] ∧
    totalFen [x] ≠ totalFen [y] := by
  simp [expected_eq_assess, assess, totalFen, FoodSplitQuantity.allocated_total, FactStatus.ofBool,
    FactStatus.and, Nat.ne_of_lt h]

/-- 两个词项只标识审查路径。代表值取一件、实付和合理量均待核的单笔记录。 -/
@[legal_model] def basisRoutes : LegalModel (List Basis) :=
  ⟨{ purchaseBasis.reading with
     conclusion := "第1条第2款按实付定基数，第12条第1款按合理生活消费需要限量。代表值不限定金额或件数。" },
   [.actual none, .reasonable ⟨1, none, .negated, false⟩]⟩

@[legal_model] def basisTerms : LegalModel.EnumerationMapping basisRoutes :=
  { entries := [("以其实际支付价款为基数", [.actual none]),
                ("在合理生活消费需要范围内", [.reasonable ⟨1, none, .negated, false⟩])] }

/-- 逐词核对代表值与登记入口，防止两个词项互换后仍覆盖相同集合。 -/
theorem routes_match (d f i : Nat) :
    let p : Purchase := ⟨d, f, i, 1, by decide, none⟩
    basisTerms.entries =
      [("以其实际支付价款为基数",
        [purchaseBasis.expected ⟨.negated, .established, .undetermined, none⟩ p []]),
       ("在合理生活消费需要范围内",
        [purchaseBasis.expected ⟨.established, .established, .undetermined, none⟩ p []])] := by
  rfl

/-- 分笔请求待核且本诉确有两笔时，合计要求保留待核。核定零和未核定仍可区分。 -/
theorem unresolved_split (p : Purchase) (h : FactStatus) :
    let check := fun n => purchaseBasis.expected ⟨.established, h, .undetermined, n⟩ p [p]
    let q := p.units + p.units
    check none = .reasonable ⟨q, none, .undetermined, false⟩ ∧
    check (some 0) = .reasonable ⟨q, some 0, .undetermined, false⟩ := by
  simp [reasonable_iff]

end CnLaw.Semantics.FoodPurchaseBasis
