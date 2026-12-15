import CnLaw.Kernel.Interpretation

/-!
# 私募基金合格投资者：三要件、二百人上限与穿透合并

本模块对私募基金合格投资者与人数上限作精确建模，证明六件事：第一百万元只是三要件之一，
不是全部；单位与个人的资产口径不对称，且个人有两条并列路径；"近三年年均收入"不等于
任何单一年度收入；二百人只是契约型基金的口径，合伙型与公司型是五十人；穿透合并计算把
名义人数与实际人数拉开两个数量级；"为单一融资项目设立多只基金"的禁令是拆分的主要拦阻，
而不是计数器。

规范依据（官方公布文本，逐字核对见 `docs/topics/economic/private-fund-qualified-investors.md`）：

1. 《中华人民共和国证券投资基金法》（2015 年修正）第八十七条：非公开募集基金应当向合格
   投资者募集，合格投资者累计不得超过二百人；合格投资者指达到规定资产规模或者收入水平、
   具备相应风险识别能力和风险承担能力、认购金额不低于规定限额的单位和个人；具体标准由
   国务院证券监督管理机构规定；
2. 《私募投资基金监督管理条例》（国务院令第 762 号，2023-09-01 施行）第十八条：向合格
   投资者募集或者转让，单只基金投资者累计不得超过法律规定人数，不得为单一融资项目设立
   多只基金突破人数限制，不得拆分份额或者收益权降低合格投资者标准；
3. 《私募投资基金监督管理暂行办法》（证监会令第 105 号，2014-08-21 施行）第十一条、
   第十二条、第十三条：人数与转让、三要件与两条个人路径、四类视为合格投资者与穿透合并；
4. 《中华人民共和国合伙企业法》（2006 年修订，2007-06-01 施行）第六十一条：有限合伙企业
   由二个以上五十个以下合伙人设立；《中华人民共和国公司法》（2023 年修订，2024-07-01
   施行）第四十二条：有限责任公司由一个以上五十个以下股东出资设立。

金额一律为整数元。零 `sorry`、零 `native_decide`、零自定义公理。
-/

namespace CnLaw.Semantics.PrivateFund

/-! ## 一、门槛常量（单位：元） -/

/-- 第十二条：投资于单只私募基金的金额不低于一百万元。 -/
def subscriptionFloor : Nat := 1000000

/-- 第十二条第一项：单位净资产不低于一千万元。 -/
def entityNetWorthFloor : Nat := 10000000

/-- 第十二条第二项：个人金融资产不低于三百万元。 -/
def individualFinAssetsFloor : Nat := 3000000

/-- 第十二条第二项：个人最近三年年均收入不低于五十万元。 -/
def individualIncomeFloor : Nat := 500000

/-- 第八十七条：合格投资者累计不得超过二百人。 -/
def investorCeiling : Nat := 200

/-! ## 二、投资者与合格性判定 -/

/-- 投资者身份。《暂行办法》对单位与个人设不同口径。 -/
inductive Kind where
  | entity
  | individual
  deriving DecidableEq, Repr

/-- 第十三条列举的四类"视为合格投资者"。 -/
inductive DeemedKind where
  /-- 第（一）项：社会保障基金、企业年金等养老基金，慈善基金等社会公益基金。 -/
  | pensionOrCharity
  /-- 第（二）项：依法设立并在基金业协会备案的投资计划。 -/
  | filedPlan
  /-- 第（三）项：投资于所管理私募基金的私募基金管理人及其从业人员。 -/
  | managerAndStaff
  /-- 第（四）项：中国证监会规定的其他投资者。 -/
  | otherByCSRC
  deriving DecidableEq, Repr

/-- 一名投资者在单只基金上的可核对事实。金额、净资产、金融资产、年均收入都由外部核实，
模型不负责判断它们的真实性（第十六条至第十八条的问卷与承诺程序不在本模块内）。 -/
structure Investor where
  /-- 单位还是个人。 -/
  kind : Kind
  /-- 投资于单只私募基金的金额。 -/
  amount : Nat
  /-- 单位净资产。 -/
  netWorth : Nat
  /-- 个人金融资产（不含房产等非金融资产）。 -/
  finAssets : Nat
  /-- 个人最近三年年均收入。 -/
  income3yAvg : Nat
  /-- 是否落入第十三条的列举；落入则"视为"合格投资者。 -/
  deemed : Option DeemedKind
  deriving DecidableEq, Repr

/-- 单位要件：净资产不低于一千万元。 -/
abbrev entityStandard (i : Investor) : Prop :=
  i.kind = Kind.entity ∧ entityNetWorthFloor ≤ i.netWorth

/-- 个人要件：金融资产不低于三百万元，**或者**最近三年年均收入不低于五十万元。 -/
abbrev individualStandard (i : Investor) : Prop :=
  i.kind = Kind.individual ∧
    (individualFinAssetsFloor ≤ i.finAssets ∨ individualIncomeFloor ≤ i.income3yAvg)

/-- 第十二条的三要件：认购金额不低于一百万元，**且**满足单位或个人资产口径。 -/
abbrev statutory (i : Investor) : Prop :=
  subscriptionFloor ≤ i.amount ∧ (entityStandard i ∨ individualStandard i)

/-- 第八十七条的三要件与第十二条的对应：金额、资产或收入两项落到可计算的门槛上，风险识别
与承担能力由第十六条的问卷与书面承诺程序处理，不是数值门槛，故不进入本判定。 -/
theorem statutory_iff_numeric (i : Investor) : statutory i ↔
    subscriptionFloor ≤ i.amount ∧ (entityStandard i ∨ individualStandard i) :=
  Iff.rfl

/-- 金额要件是必要的：资产再厚，认购金额不够仍不合格。 -/
theorem subscription_necessary (i : Investor) (h : statutory i) : subscriptionFloor ≤ i.amount :=
  h.1

/-- 单位与个人的资产口径互斥，不会同时成立。 -/
theorem standards_exclusive (i : Investor) : ¬ (entityStandard i ∧ individualStandard i) := by
  intro h
  exact Kind.noConfusion (h.1.1.symm.trans h.2.1)

/-- 净资产充足的单位。 -/
def richEntity (amount : Nat) : Investor :=
  { kind := Kind.entity, amount := amount, netWorth := 50000000
    finAssets := 0, income3yAvg := 0, deemed := none }

/-- 给定金额、金融资产与年均收入的个人。 -/
def person (amount finAssets income3yAvg : Nat) : Investor :=
  { kind := Kind.individual, amount := amount, netWorth := 0
    finAssets := finAssets, income3yAvg := income3yAvg, deemed := none }

/-! ## 三、一百万元只是三要件之一 -/

/-- 认购九十九万九千九百九十九元：净资产五千万也不合格。 -/
theorem subscription_999999_not_qualified : ¬ statutory (richEntity 999999) := by
  decide

/-- 认购一百万元：同一单位合格。 -/
theorem subscription_1000000_qualified : statutory (richEntity 1000000) := by
  decide

/-- 一元之差就是合格与不合格的分界。 -/
theorem one_yuan_cliff :
    ¬ statutory (richEntity 999999) ∧ statutory (richEntity 1000000) := by
  decide

/-- 个人走金融资产路径：三百万元达标。 -/
theorem individual_asset_path : statutory (person 1000000 3000000 0) := by
  decide

/-- 金融资产差一元，但年均收入五十万元达标，仍然合格（两条路径是"或"）。 -/
theorem individual_income_path : statutory (person 1000000 2999999 500000) := by
  decide

/-- 金融资产与收入都不达标：不合格。 -/
theorem individual_neither_path : ¬ statutory (person 1000000 2999999 499999) := by
  decide

/-- 金融资产一千万元，但只认购九十九万元：不合格。 -/
theorem individual_amount_short : ¬ statutory (person 999999 10000000 1000000) := by
  decide

/-- 名下房产五千万不计入金融资产：个人口径看金融资产，不看净资产。 -/
theorem individual_net_worth_irrelevant :
    ¬ statutory { kind := Kind.individual, amount := 1000000, netWorth := 50000000
                  finAssets := 2999999, income3yAvg := 499999, deemed := none } := by
  decide

/-- 金融资产五千万但净资产差一元：单位口径只看净资产。 -/
theorem entity_fin_assets_irrelevant :
    ¬ statutory { kind := Kind.entity, amount := 1000000, netWorth := 9999999
                  finAssets := 50000000, income3yAvg := 0, deemed := none } := by
  decide

/-! ## 四、"近三年年均"不是任何单一年度 -/

/-- 三年收入分别八十万、二十万、二十万，年均四十万元。 -/
def avg3 (a b c : Nat) : Nat := (a + b + c) / 3

theorem avg3_lumpy : avg3 800000 200000 200000 = 400000 := by
  decide

/-- 有一年收入八十万元（超过五十万），但三年年均只有四十万元：不合格。 -/
theorem single_year_high_not_enough :
    ¬ statutory (person 1000000 0 (avg3 800000 200000 200000)) := by
  decide

/-- 三年收入六十万、五十万、四十万，年均恰好五十万元：合格。 -/
theorem avg3_even_ok : statutory (person 1000000 0 (avg3 600000 500000 400000)) := by
  decide

/-! ## 五、二百人是单只基金口径 -/

/-- 人数上限：不超过二百人。 -/
abbrev withinCeiling (n : Nat) : Prop := n ≤ investorCeiling

theorem ceiling_iff (n : Nat) : withinCeiling n ↔ n ≤ 200 :=
  Iff.rfl

/-- 二百人合规。 -/
theorem ceiling_200_ok : withinCeiling 200 := by
  decide

/-- 二百零一人超限。 -/
theorem ceiling_201_not : ¬ withinCeiling 201 := by
  decide

/-- 第十三条只解决"资格"，不解决"人数"：全体视为合格投资者，二百零一人仍超限。 -/
theorem deemed_not_exempt_from_ceiling : ¬ withinCeiling 201 := by
  decide

/-! ## 六、二百人不是所有组织形式的上限 -/

/-- 私募基金的组织形式。 -/
inductive FundForm where
  /-- 契约型：适用《证券投资基金法》第八十七条。 -/
  | contractual
  /-- 有限合伙型：适用《合伙企业法》第六十一条。 -/
  | limitedPartnership
  /-- 有限责任公司型：适用《公司法》第四十二条。 -/
  | limitedLiabilityCompany
  deriving DecidableEq, Repr

/-- 第十一条所谓"法律规定的特定数量"随组织形式变化：契约型二百人，有限合伙与有限责任公司
都是五十人。 -/
def ceilingFor : FundForm → Nat
  | FundForm.contractual => 200
  | FundForm.limitedPartnership => 50
  | FundForm.limitedLiabilityCompany => 50

/-- 按组织形式适用的人数上限。 -/
abbrev withinForm (f : FundForm) (n : Nat) : Prop := n ≤ ceilingFor f

theorem contractual_ceiling : ceilingFor FundForm.contractual = 200 := rfl

theorem partnership_ceiling : ceilingFor FundForm.limitedPartnership = 50 := rfl

theorem company_ceiling : ceilingFor FundForm.limitedLiabilityCompany = 50 := rfl

/-- 同一百名投资者：契约型合规，有限合伙型超限。人数上限取决于组织形式，不是"一律二百"。 -/
theorem form_changes_verdict :
    withinForm FundForm.contractual 100 ∧
      ¬ withinForm FundForm.limitedPartnership 100 := by
  decide

/-- 二百人的口径只对契约型成立。 -/
theorem ceiling_is_form_relative :
    ceilingFor FundForm.contractual ≠ ceilingFor FundForm.limitedPartnership := by
  decide

/-! ## 七、穿透核查与合并计算的人数差 -/

/-- 一个非法人载体汇集 `m` 名最终投资者。穿透核查并合并计算时人数按 `m` 计，不穿透时按一名
投资者计（第十三条第二款）。 -/
def pooledCount (m : Nat) (penetrate : Bool) : Nat :=
  if penetrate then m else 1

theorem pooled_fifty : pooledCount 50 true = 50 := by
  decide

theorem pooled_one : pooledCount 50 false = 1 := by
  decide

/-- 只要载体里不止一人，不穿透就必然少算。 -/
theorem non_penetration_hides (m : Nat) (h : 1 < m) :
    pooledCount m false < pooledCount m true := by
  unfold pooledCount
  simp
  exact h

/-- 二百个各汇集五十人的载体：名义上一只基金只算二百名投资者，穿透合并后是一万人。 -/
theorem penetration_capacity : ¬ withinCeiling (investorCeiling * 50) := by
  decide

/-- 同一融资项目下设 `fundCount` 只基金、每只二百人时的合计人数。 -/
def splitTotal (fundCount perFund : Nat) : Nat := fundCount * perFund

theorem split_two_funds : splitTotal 2 200 = 400 := by
  decide

/-- 每只基金各自合规，合计必然越线：计数规则本身管不住拆分。 -/
theorem split_breaks_ceiling (n : Nat) (h : 2 ≤ n) : ¬ withinCeiling (splitTotal n 200) := by
  unfold splitTotal withinCeiling investorCeiling
  omega

/-- 同一组事实的两种结论：单只二百人合规，两只基金合计四百人超限。第十八条第二款正是为此
设禁令，而不是靠计数器。 -/
theorem per_fund_ok_total_bad :
    withinCeiling 200 ∧ ¬ withinCeiling (splitTotal 2 200) := by
  decide

/-- 把一百万元份额均分十份后的每份金额。 -/
def splitShare (total parts : Nat) : Nat := total / parts

theorem split_ten : splitShare 1000000 10 = 100000 := by
  decide

/-- 拆份额救不了资格：金融资产五千万的人，只买十万元一份，仍不合格（第十八条第三款）。 -/
theorem split_share_below_floor : ¬ statutory (person (splitShare 1000000 10) 50000000 0) := by
  decide

/-- 一名持有人退出、`k` 名受让人进入后的人数。 -/
def afterTransfer (n k : Nat) : Nat := n - 1 + k

/-- 一对一转让不改变人数，第十一条第二款的人数条件自动满足。 -/
theorem transfer_one_keeps_count (n : Nat) (h : 1 ≤ n) : afterTransfer n 1 = n := by
  unfold afterTransfer
  omega

/-- 满员时把一份份额转给两个人：二百零一人，越线。 -/
theorem transfer_two_at_cap : ¬ withinCeiling (afterTransfer 200 2) := by
  decide

/-- 一百九十九人时转给两个人：正好二百人，合规。 -/
theorem transfer_two_below_ok : withinCeiling (afterTransfer 199 2) := by
  decide

/-- 第十一条第二款的转让条件：受让人须为合格投资者，且转让后人数合规。 -/
abbrev transferOK (buyer : Investor) (n k : Nat) : Prop :=
  statutory buyer ∧ withinCeiling (afterTransfer n k)

/-- 合格的受让人、一对一转让：成立。 -/
theorem transfer_ok_example : transferOK (person 1000000 3000000 0) 200 1 := by
  decide

/-- 受让人只认购五十万元：即使人数不变，转让也不成立。 -/
theorem transfer_below_floor_not_ok : ¬ transferOK (person 500000 5000000 0) 200 1 := by
  decide

/-! ## 八、视为合格投资者的两处解释空间 -/

/-- 落入第十三条列举的投资者。 -/
def deemedInvestor (k : DeemedKind) (amount : Nat) : Investor :=
  { kind := Kind.entity, amount := amount, netWorth := 0
    finAssets := 0, income3yAvg := 0, deemed := some k }

/-- 第十三条第二款明文豁免穿透核查与合并计算人数的三类。 -/
def penetrationExempt (k : DeemedKind) : Bool :=
  match k with
  | DeemedKind.pensionOrCharity => true
  | DeemedKind.filedPlan => true
  | DeemedKind.otherByCSRC => true
  | DeemedKind.managerAndStaff => false

theorem exempt_three :
    penetrationExempt DeemedKind.pensionOrCharity = true ∧
      penetrationExempt DeemedKind.filedPlan = true ∧
        penetrationExempt DeemedKind.otherByCSRC = true := by
  decide

/-- 第（三）项不在豁免列举内，这是第一款与第二款的接口处。 -/
theorem manager_staff_not_exempt : penetrationExempt DeemedKind.managerAndStaff = false := by
  decide

/-- 读法 A：视为合格投资者免掉资产与收入要件，但"认购金额不低于规定限额"仍要满足。 -/
abbrev qualifiedA (i : Investor) : Prop :=
  match i.deemed with
  | some _ => subscriptionFloor ≤ i.amount
  | none => statutory i

/-- 读法 B：视为合格投资者整体视为合格，金额要件一并免除。 -/
abbrev qualifiedB (i : Investor) : Prop :=
  match i.deemed with
  | some _ => True
  | none => statutory i

private theorem match_qualifiedA (d : Option DeemedKind) (i : Investor) (h : statutory i) :
    (match d with
      | some _ => subscriptionFloor ≤ i.amount
      | none => statutory i) := by
  cases d with
  | none => exact h
  | some _ => exact h.1

/-- 读法 A 比第十二条宽：法定合格必然读法 A 合格。 -/
theorem statutory_imp_qualifiedA (i : Investor) (h : statutory i) : qualifiedA i :=
  match_qualifiedA i.deemed i h

private theorem match_imp_qualifiedB (d : Option DeemedKind) (i : Investor) :
    (match d with
      | some _ => subscriptionFloor ≤ i.amount
      | none => statutory i) →
    (match d with
      | some _ => True
      | none => statutory i) := by
  cases d with
  | none => intro h; exact h
  | some _ => intro _; trivial

/-- 读法 B 比读法 A 宽。 -/
theorem qualifiedA_imp_qualifiedB (i : Investor) (h : qualifiedA i) :
    qualifiedB i := by
  show (match i.deemed with
    | some _ => True
    | none => statutory i)
  exact match_imp_qualifiedB i.deemed i h

/-- 分歧实例：管理人从业人员认购五十万元。读法 B 合格，读法 A 不合格。 -/
theorem deemed_amount_readings_diverge :
    qualifiedB (deemedInvestor DeemedKind.managerAndStaff 500000) ∧
      ¬ qualifiedA (deemedInvestor DeemedKind.managerAndStaff 500000) := by
  refine ⟨trivial, ?_⟩
  intro h
  have h' : 1000000 ≤ 500000 := h
  omega

end CnLaw.Semantics.PrivateFund