import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 公募基金投资范围、发行申购上限、基金类别与罚则衔接

《中华人民共和国证券投资基金法》（2015 年修正，`cn_03_018`）第 72 条、第 73 条第 1 款第（六）项、第 130 条，
《公开募集证券投资基金运作管理办法》（证监会令第 104 号，2014-08-08 施行）第 30 条、第 31 条、
第 32 条第 1 款第（三）项、第 54 条、第 56 条第（八）（九）项。

比例限制、持有其他基金、杠杆与流动性下限由 `InvestmentLimits` 覆盖，建仓期与被动超限调整由
`AdjustmentPeriods` 覆盖；本模块只补充旧草稿中主干尚未覆盖的部分：

1. 基金法第 72 条的投资标的范围；
2. 第 32 条第 1 款第（三）项股票发行申购的双上限，以及第 30、31 条基金类别与投资方向比例；
3. 第 54 条、第 56 条第（八）（九）项与基金法第 130 条的罚则通道。

金额与市值按人民币分计，比例用交叉相乘的整数比较，不用浮点。
-/

namespace CnLaw.Semantics.SecuritiesFunds.FundLimitsSupplement

open CnLaw

/-! ## 法源 -/

@[legal_source] def fundLawArt72 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 72, "1"⟩
  quotation := "基金财产应当用于下列投资：（一）上市交易的股票、债券；（二）国务院证券监督管理机构规定的其他证券及其衍生品种。"

@[legal_source] def measuresArt30 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 30, "0"⟩
  quotation := "基金合同和基金招募说明书应当按照下列规定载明基金的类别：（一）百分之八十以上的基金资产投资于股票的，为股票基金；（二）百分之八十以上的基金资产投资于债券的，为债券基金；（三）仅投资于货币市场工具的，为货币市场基金；（四）百分之八十以上的基金资产投资于其他基金份额的，为基金中基金；（五）投资于股票、债券、货币市场工具或其他基金份额，并且股票投资、债券投资、基金投资的比例不符合第（一）项、第（二）项、第（四）项规定的，为混合基金；（六）中国证监会规定的其他基金类别。"

@[legal_source] def measuresArt31 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 31, "0"⟩
  quotation := "基金名称显示投资方向的，应当有百分之八十以上的非现金基金资产属于投资方向确定的内容。"

@[legal_source] def measuresArt32p1 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 32, "1"⟩
  quotation := "基金管理人运用基金财产进行证券投资，不得有下列情形：（一）一只基金持有一家公司发行的证券，其市值超过基金资产净值的百分之十；（二）同一基金管理人管理的全部基金持有一家公司发行的证券，超过该证券的百分之十；（三）基金财产参与股票发行申购，单只基金所申报的金额超过该基金的总资产，单只基金所申报的股票数量超过拟发行股票公司本次发行股票的总量；（四）一只基金持有其他基金（不含货币市场基金），其市值超过基金资产净值的百分之十，但基金中基金除外；（五）基金中基金持有其他单只基金，其市值超过基金资产净值的百分之二十，或者投资于其他基金中基金；（六）基金总资产超过基金净资产的百分之一百四十；（七）违反基金合同关于投资范围、投资策略和投资比例等约定；（八）中国证监会规定禁止的其他情形。"

@[legal_source] def measuresArt54 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 54, "0"⟩
  quotation := "基金管理人违反本办法第三十二条的规定运用基金财产进行证券投资、情节严重的，或者违反本办法第三十三条的规定从事关联交易的，依照《证券投资基金法》第一百三十条的规定处罚。"

@[legal_source] def measuresArt56 : LawSource.SourceText where
  provision := ⟨.registered "public_fund_operation_measures", "2014-08-08", ArticleId.ordinary 56, "0"⟩
  quotation := "基金管理人从事基金运作活动，有下列情形之一的，中国证监会可以对基金管理人及其直接负责的主管人员和其他直接责任人员，采取相关行政监管措施并记入诚信档案；情节严重的，可单处或者并处警告、三万元以下罚款：（一）未按照本办法第十一条规定发售基金份额；（二）未按照本办法第十二条规定及时办理验资和基金备案手续；（三）未按照本办法第十五条规定办理申购、赎回业务，涉及损害基金财产和基金份额持有人利益的；（四）未按照本办法第十七条的规定计算基金份额申购、赎回价格；（五）基金管理人违反本办法第十八条的规定，在基金合同约定之外的日期或者时间办理基金份额的申购、赎回或者转换的；（六）未按照本办法第二十条的规定确认申购、赎回的有效性，并支付赎回款项；（七）未按照本办法第二十三条第二款、第二十四条第一款的规定办理赎回申请；（八）未按照本办法第二十八条的规定保持现金或者政府债券；（九）未按照本办法第三十四条、第三十五条的规定调整投资比例；（十）未按照本办法第三十七条、第三十八条的规定进行收益分配；（十一）未按照本办法第三十九条的规定办理基金转换运作方式或者合并；（十二）未按照本办法第四十一条的规定报告、说明有关情况，报送解决方案，或者召开基金份额持有人大会；（十三）技术系统出现故障，影响基金正常运作，损害持有人利益的。"

@[legal_source] def fundLawArt130 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_018", "2015-04-24", ArticleId.ordinary 130, "1"⟩
  quotation := "基金管理人、基金托管人有本法第七十三条第一款第六项规定行为的，除依照《中华人民共和国证券法》的有关规定处罚外，对直接负责的主管人员和其他直接责任人员暂停或者撤销基金从业资格。"

/-! ## 一、基金法第 72 条投资标的范围 -/

/-- 第 72 条列举的投资标的类别，不表示行动。 -/
@[legal_auxiliary "将基金法第 72 条列举的标的与列举外其他标的分开的输入分类，具体范围判定由 art72Scope 承担"]
inductive AssetClass where
  | listedStock
  | listedBond
  | csrcDesignated
  | derivative
  | unlistedOther
  deriving DecidableEq, Repr

/-- 第 72 条范围内的标的返回 `true`，列举外其他标的返回 `false`。 -/
@[legal_model] def art72Scope : AssetClass → Bool
  | .listedStock => true
  | .listedBond => true
  | .csrcDesignated => true
  | .derivative => true
  | .unlistedOther => false

@[legal_model] def assetScopeRule : LegalModel (AssetClass → Bool) :=
  ⟨{ source := fundLawArt72
     methods := [.literal]
     conclusion := "基金财产应当投资于上市交易的股票、债券，或者国务院证券监督管理机构规定的其他证券及其衍生品种；列举之外的未上市其他标的不在允许范围。"
     scopeNote := "只核验第 72 条列举的投资标的范围，不判断具体品种是否属于证监会规定范围。"
     assumptions := ["具体标的分类由外部依据上市状态与证监会规定核实。"]
     externalFacts := ["拟投资标的是否属于上市交易股票、上市交易债券、证监会规定的其他证券或其衍生品种。"] },
   art72Scope⟩

theorem art72_excludes_unlisted : art72Scope .unlistedOther = false := rfl

theorem art72_covers_listed :
    art72Scope .listedStock = true ∧ art72Scope .listedBond = true :=
  ⟨rfl, rfl⟩

/-! ## 二、股票发行申购上限（第 32 条第 1 款第（三）项） -/

/-- 一只基金参与股票发行申购的申报数据。 -/
@[legal_model] structure Subscription where
  /-- 单只基金申报金额（分）。 -/
  amount : Nat
  /-- 该基金总资产（分）。 -/
  fundTotal : Nat
  /-- 单只基金申报股票数量。 -/
  shares : Nat
  /-- 拟发行股票公司本次发行总量。 -/
  offered : Nat
  deriving DecidableEq, Repr

/-- 申报金额不超过基金总资产，且申报数量不超过本次发行总量。 -/
@[legal_model] def subscriptionCap (s : Subscription) : Bool :=
  decide (s.amount ≤ s.fundTotal ∧ s.shares ≤ s.offered)

@[legal_model] def subscriptionRule : LegalModel (Subscription → Bool) :=
  ⟨{ source := measuresArt32p1
     methods := [.literal]
     conclusion := "基金财产参与股票发行申购，单只基金申报金额不得超过该基金总资产，申报股票数量不得超过拟发行公司本次发行总量。"
     scopeNote := "只核验第（三）项两个申购上限，不核验第（一）（二）（四）（五）（六）项比例。"
     assumptions := ["金额以人民币分计，股票数量以同一最小单位计；「超过」不含本数，等于上限仍合规。"]
     externalFacts := ["申报金额、基金总资产、申报数量与本次发行总量。"] },
   subscriptionCap⟩

theorem subscription_cap_uses_total_assets :
    subscriptionCap ⟨130_000_000, 140_000_000, 1_000_000, 1_000_000⟩ = true ∧
      (130_000_000 ≤ 100_000_000) = false := by decide

@[legal_auxiliary "总资产不小于净值时的纯算术传递引理，不单独表达法律判断"]
theorem subscription_nav_implies_total {a nav total : Nat} (h : nav ≤ total) (ha : a ≤ nav) :
    a ≤ total := by omega

/-! ## 三、基金类别与投资方向（第 30、31 条） -/

/-- 比例是否达到百分之八十；分母为零时返回无法计算。 -/
@[legal_auxiliary "股票、债券、基金份额和投资方向共用的比例门槛算术辅助，分母为零时显式返回 none"]
def ratioAtLeast80 (part whole : Nat) : Option Bool :=
  if whole = 0 then none else some (decide (4 * whole ≤ 5 * part))

/-- 零分母无法计算，正分母时按交叉相乘判定。 -/
@[legal_auxiliary "百分之八十比例辅助函数的零分母与正分母算术引理，不单独表达法律判断"]
theorem ratioAtLeast80_none_iff (part whole : Nat) :
    ratioAtLeast80 part whole = none ↔ whole = 0 := by
  unfold ratioAtLeast80
  by_cases h : whole = 0 <;> simp [h]

@[legal_auxiliary "百分之八十比例辅助函数在正分母下的计算式，不单独表达法律判断"]
theorem ratioAtLeast80_some_of_pos (part whole : Nat) (h : 0 < whole) :
    ratioAtLeast80 part whole = some (decide (4 * whole ≤ 5 * part)) := by
  have hne : whole ≠ 0 := by omega
  simp [ratioAtLeast80, hne]

/-- 第 30 条第（一）项：百分之八十以上的基金资产投资于股票的，为股票基金；资产为零时无法计算。 -/
@[legal_model] def stockFund (stock assets : Nat) : Option Bool :=
  ratioAtLeast80 stock assets

/-- 第 30 条第（二）项：百分之八十以上的基金资产投资于债券的，为债券基金；资产为零时无法计算。 -/
@[legal_model] def bondFund (bond assets : Nat) : Option Bool :=
  ratioAtLeast80 bond assets

/-- 第 30 条第（四）项：百分之八十以上的基金资产投资于其他基金份额的，为基金中基金；资产为零时无法计算。 -/
@[legal_model] def fofFund (fundShares assets : Nat) : Option Bool :=
  ratioAtLeast80 fundShares assets

/-- 第 30 条第（一）（二）（四）项三项比例条件均未达到；仅在资产总额为正且三项均有确定结果时给出结果。 -/
@[legal_model] def threeRatiosUnmet (stock bond fundShares assets : Nat) : Option Bool :=
  match stockFund stock assets, bondFund bond assets, fofFund fundShares assets with
  | some s, some b, some f => some (!s && !b && !f)
  | _, _, _ => none

/-- 第 31 条：名称显示投资方向的，百分之八十以上非现金基金资产属于该方向；非现金资产为零时无法计算。 -/
@[legal_model] def directionFloor (directed nonCash : Nat) : Option Bool :=
  ratioAtLeast80 directed nonCash

@[legal_model] def fundCategoryRule :
    LegalModel (Nat × Nat × Nat × Nat → Option Bool × Option Bool × Option Bool) :=
  ⟨{ source := measuresArt30
     methods := [.literal]
     conclusion := "按第 30 条第（一）（二）（四）项分别判断股票、债券、基金份额是否达到基金资产百分之八十；基金资产总额为零时返回无法计算。"
     scopeNote := "只核验第 30 条股票基金、债券基金、基金中基金三项比例门槛，不判断货币市场基金、第（五）项实际投向及证监会规定的其他类别。"
     assumptions := ["同一资产口径下股票、债券、基金份额合计不超过基金资产；比例门槛为百分之八十含本数；资产总额为零时无法计算。"]
     externalFacts := ["基金资产总额及股票、债券、其他基金份额的投资金额；若需完整分类还须实际投向、货币市场工具占比及证监会规定的其他类别。"] },
   fun p => (stockFund p.1 p.2.2.2, bondFund p.2.1 p.2.2.2, fofFund p.2.2.1 p.2.2.2)⟩

@[legal_model] def threeRatiosUnmetRule : LegalModel (Nat × Nat × Nat × Nat → Option Bool) :=
  ⟨{ source := measuresArt30
     methods := [.literal]
     conclusion := "第 30 条第（一）（二）（四）项三项比例条件均未达到时返回 true；仅表示三项比例均未达到，不单独认定第（五）项混合基金，也不排除第（三）项货币市场基金或第（六）项其他类别。"
     scopeNote := "只作三项比例条件的筛查，不把结果当作完整基金类别结论；实际投向构成、货币市场工具占比或条项重叠时仍须另行核对。"
     assumptions := ["基金资产总额为零时无法计算并返回 none。"]
     externalFacts := ["基金资产总额及股票、债券、其他基金份额的投资金额；实际投向构成及货币市场工具占比。"] },
   fun p => threeRatiosUnmet p.1 p.2.1 p.2.2.1 p.2.2.2⟩

@[legal_model] def directionRule : LegalModel (Nat × Nat → Option Bool) :=
  ⟨{ source := measuresArt31
     methods := [.literal]
     conclusion := "基金名称显示投资方向的，非现金基金资产中属于该方向的比例不得低于百分之八十；非现金基金资产为零时无法计算。"
     scopeNote := "只核验第 31 条比例下限，分母为非现金基金资产而非基金总资产或净值。"
     assumptions := ["「百分之八十以上」含本数；分母为非现金基金资产；分母为零时返回无法计算。"]
     externalFacts := ["基金名称显示的投资方向及归属于该方向的非现金基金资产金额、非现金基金资产总额。"] },
   fun p => directionFloor p.1 p.2⟩

theorem zero_assets_categories_unavailable (stock bond fundShares : Nat) :
    stockFund stock 0 = none ∧ bondFund bond 0 = none ∧ fofFund fundShares 0 = none := by
  simp [stockFund, bondFund, fofFund, ratioAtLeast80]

theorem stock_bond_exclusive {stock bond assets : Nat} (hpos : 0 < assets)
    (hs : stockFund stock assets = some true) (hb : bondFund bond assets = some true)
    (h : stock + bond ≤ assets) : False := by
  have hne : assets ≠ 0 := by omega
  simp [stockFund, bondFund, ratioAtLeast80, hne] at hs hb
  omega

theorem stock_fof_exclusive {stock fundShares assets : Nat} (hpos : 0 < assets)
    (hs : stockFund stock assets = some true) (hf : fofFund fundShares assets = some true)
    (h : stock + fundShares ≤ assets) : False := by
  have hne : assets ≠ 0 := by omega
  simp [stockFund, fofFund, ratioAtLeast80, hne] at hs hf
  omega

theorem bond_fof_exclusive {bond fundShares assets : Nat} (hpos : 0 < assets)
    (hb : bondFund bond assets = some true) (hf : fofFund fundShares assets = some true)
    (h : bond + fundShares ≤ assets) : False := by
  have hne : assets ≠ 0 := by omega
  simp [bondFund, fofFund, ratioAtLeast80, hne] at hb hf
  omega

theorem three_ratios_unmet_witness :
    threeRatiosUnmet 45 55 0 100 = some true := by decide

theorem three_ratios_unmet_zero_assets_unavailable :
    threeRatiosUnmet 0 0 0 0 = none := rfl

/-- 第 31 条的分母是非现金基金资产：总资产一亿、现金两千万、方向资产六千四百万时，
非现金资产八千万的八成恰好达标，但按总资产仅六成四。 -/
theorem direction_floor_ignores_cash :
    directionFloor 64_000_000 80_000_000 = some true ∧
      (4 * 100_000_000 ≤ 5 * 64_000_000) = false := by decide

/-- 方向比例差一分钱即不达标。 -/
theorem direction_one_fen_short :
    directionFloor 63_999_999 80_000_000 = some false := by decide

/-- 非现金资产为零时无法计算，不把空分母判为达标。 -/
theorem direction_zero_denominator_unavailable (directed : Nat) :
    directionFloor directed 0 = none := by
  simp [directionFloor, ratioAtLeast80]

/-! ## 四、罚则衔接（办法第 54、56 条与基金法第 130 条） -/

/-- 本模块处理的违规类型，仅作通道映射的输入分类。 -/
@[legal_auxiliary "按被违反的基金法或运作办法条文划分的违规类型输入编码，具体罚则通道由 sanctionRoute 承担"]
inductive Violation where
  | art32Serious
  | art32Minor
  | art33RelatedParty
  | art73Item6
  | art28Liquidity
  | art34Build
  | art35Adjust
  deriving DecidableEq, Repr

/-- 罚则与行政监管措施通道编码。 -/
@[legal_auxiliary "将办法第 54、56 条和基金法第 130 条等处理通道编码的输出分类，具体规则由 sanctionRoute 承担"]
inductive SanctionRoute where
  | fundLaw130
  | measure56_8
  | measure56_9
  | noNamedRoute
  deriving DecidableEq, Repr

/-- 第 54 条只在情节严重时把第 32 条接到基金法第 130 条；第 56 条第（九）项只管第 34、35 条调整义务。 -/
@[legal_model] def sanctionRoute : Violation → SanctionRoute
  | .art32Serious => .fundLaw130
  | .art33RelatedParty => .fundLaw130
  | .art73Item6 => .fundLaw130
  | .art28Liquidity => .measure56_8
  | .art34Build => .measure56_9
  | .art35Adjust => .measure56_9
  | .art32Minor => .noNamedRoute

@[legal_model] def sanctionRouteRule : LegalModel (Violation → SanctionRoute) :=
  ⟨{ source := measuresArt54
     methods := [.literal, .systematic]
     supporting :=
       [⟨measuresArt56, .relatedProvision,
         "第 56 条第（八）项将未按第 28 条保持现金或政府债券列入行政监管措施；第（九）项将未按第 34、35 条调整投资比例列入同一通道。"⟩,
        ⟨fundLawArt130, .relatedProvision,
         "基金法第 130 条对应第 73 条第 1 款第（六）项行为。"⟩]
     conclusion := "违反第 32 条情节严重或违反第 33 条关联交易的，依基金法第 130 条处罚；违反第 28 条流动性要求走办法第 56 条第（八）项；违反第 34、35 条建仓或调整义务走第 56 条第（九）项；第 32 条未达情节严重的，办法与基金法罚则均未点名通道。"
     scopeNote := "只核对违规类型对应的罚则或行政监管措施通道，不判断情节严重认定与具体处罚幅度。"
     assumptions := ["违规行为已被认定，且第 32 条是否情节严重由外部执法认定。"]
     externalFacts := ["被违反的义务条文、是否构成情节严重、行为是否属于第 73 条第 1 款第（六）项。"] },
   sanctionRoute⟩

theorem art32_severity_split : sanctionRoute .art32Serious ≠ sanctionRoute .art32Minor := by decide

theorem art32_ordinary_breach_has_no_named_route :
    sanctionRoute .art32Minor = .noNamedRoute := rfl

theorem adjustment_route_not_art32_route :
    sanctionRoute .art35Adjust ≠ sanctionRoute .art32Minor := by decide

theorem liquidity_route_is_administrative_measure :
    sanctionRoute .art28Liquidity = .measure56_8 := rfl

theorem art73_item6_route_is_fund_law_130 :
    sanctionRoute .art73Item6 = .fundLaw130 := rfl

theorem only_minor_art32_is_unaddressed :
    ∀ v, sanctionRoute v = .noNamedRoute → v = .art32Minor := by
  intro v h
  cases v <;> simp [sanctionRoute] at h ⊢

end CnLaw.Semantics.SecuritiesFunds.FundLimitsSupplement