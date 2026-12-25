import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.OpenEnumeration

/-!
# 《中华人民共和国台湾同胞投资保护法》· 权益处置、出资与汇款范围
2019-12-28 第二次修正（权威版别 `2019-12-28`），修正决定自2020-01-01施行。
国家市场监督管理总局 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_cc91604ef2b44c45a63e8d79d241046f.html
第5、6、10条。已核定本法所称投资者身份。一次考察同一标的，分类可重叠。
结论限于各条明文路径，不推定已取得个案许可或已完成任何交易。
-/
namespace CnLaw.Semantics.Economic.CrossStraitInvestment.Proceeds
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

@[legal_source] def rightsText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_018", "2019-12-28", .ordinary 5, "1"⟩
  quotation := "台湾同胞投资者投资的财产、工业产权、投资收益和其他合法权益，可以依法转让和继承。"

/-- 对同一权益分别核对转让与继承。“依法”在两条路径上分别查明。
other 为与本项权益有关的兜底判断，资料不足时传入待定。 -/
@[legal_model] def disposition (property industrial returns other transferLaw successionLaw :
    FactStatus) : FactStatus × FactStatus :=
  let listed := (property.or industrial).or returns
  let covered := (Residual.explicit id).assess listed other
  (covered.and transferLaw, covered.and successionLaw)

@[legal_model] def dispositionBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := rightsText, methods := [.literal]
     conclusion := "投资的财产、工业产权、投资收益或其他合法权益均可进入依法转让和继承的审查。"
     scopeNote := "判断第5条的两种处置途径，不从一项的合法条件已满足推定另一项也满足。"
     externalFacts := ["标的类别、其他合法权益认定、转让所需其他法定条件、继承所需其他法定条件。"] },
   disposition⟩

theorem disposition_iff (p i r o t h : FactStatus) :
    let included := p = .established ∨ i = .established ∨ r = .established ∨ o = .established
    ((disposition p i r o t h).1 = .established ↔ included ∧ t = .established) ∧
    ((disposition p i r o t h).2 = .established ↔ included ∧ h = .established) := by
  have any (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [disposition, Residual.assess, id, FactStatus.and_eq_established_iff, any, or_assoc]

theorem unlisted_right (o : FactStatus) :
    disposition .negated .negated .negated o .established .established = (o, o) := by
  cases o <;> decide

theorem independent_paths (t h : FactStatus) :
    disposition .undetermined .undetermined .established .undetermined t h = (t, h) := by
  cases t <;> cases h <;> decide

example : disposition .negated .negated .established .negated .established .undetermined =
    (.established, .undetermined) ∧
    disposition .negated .negated .negated .undetermined .established .negated =
    (.undetermined, .negated) := by decide

@[legal_source] def formsText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_018", "2019-12-28", .ordinary 6, "1"⟩
  quotation := "台湾同胞投资者可以用可自由兑换货币、机器设备或者其他实物、工业产权、非专利技术等作为投资。"

@[legal_source] def reinvestText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_018", "2019-12-28", .ordinary 6, "2"⟩
  quotation := "台湾同胞投资者可以用投资获得的收益进行再投资。"

/-- 第一分量核对出资形式，“等”项由个案认定，未查明不得填否定。
第二分量只核对原投资获得的收益能否走第二款的收益再投资路径。 -/
@[legal_model] def investment (convertible tangible industrial knowHow additional returns :
    FactStatus) : FactStatus × FactStatus :=
  let named := (convertible.or tangible).or (industrial.or knowHow)
  ((Residual.explicit id).assess named additional, returns)

@[legal_model] def investmentBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := formsText, methods := [.literal, .systematic]
     supporting := [⟨reinvestText, .relatedProvision, "第二款明列用收益再投资，不以第一款的已知分类为前提。"⟩]
     conclusion := "第一款明列形式以外保留等项判断。投资获得的收益可按第二款再投资。"
     scopeNote := "区分出资形式与资金来源。只核定条文覆盖，不认定实际准入、出资效力或收益数额。"
     externalFacts := ["可自由兑换货币、机器设备或其他实物、工业产权、非专利技术、等项涵盖情况及收益来源。"] },
   investment⟩

theorem investment_iff (c t i k a r : FactStatus) :
    ((investment c t i k a r).1 = .established ↔
      c = .established ∨ t = .established ∨ i = .established ∨ k = .established ∨
        a = .established) ∧
    ((investment c t i k a r).2 = .established ↔ r = .established) := by
  have any (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [investment, Residual.assess, id, any, or_assoc]

theorem residual_and_returns (a r : FactStatus) :
    investment .negated .negated .negated .negated a r = (a, r) := by
  cases a <;> cases r <;> decide

/-- 同一工业产权落入两条的列举，但是否可以依法转让仍须另核。 -/
theorem industrial_property (t h r : FactStatus) :
    (investment .negated .negated .established .negated .undetermined r).1 = .established ∧
    disposition .negated .established r .undetermined t h = (t, h) := by
  cases t <;> cases h <;> cases r <;> decide

example : investment .negated .negated .negated .negated .undetermined .established =
    (.undetermined, .established) ∧
    investment .negated .established .negated .undetermined .undetermined .negated =
    (.established, .negated) := by decide

@[legal_source] def remittanceText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_018", "2019-12-28", .ordinary 10, "1"⟩
  quotation := "台湾同胞投资者依法获得的投资收益、其他合法收入和清算后的资金，可以依法汇回台湾或者汇往境外。"

/-- lawfulReturn 是对该笔投资收益是否依法取得的认定。otherIncome 已含合法收入条件，
afterLiquidation 为该投资者清算后的资金。两个去向分别核定各自的依法汇款条件。 -/
@[legal_model] def remittance (returns lawfulReturn otherIncome afterLiquidation toTaiwan abroad :
    FactStatus) : FactStatus × FactStatus :=
  let funds := (returns.and lawfulReturn).or (otherIncome.or afterLiquidation)
  (funds.and toTaiwan, funds.and abroad)

@[legal_model] def remittanceBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := remittanceText, methods := [.literal, .systematic]
     supporting := [⟨reinvestText, .relatedProvision, "对照收益再投资，另核汇款所需条件。"⟩]
     conclusion := "依法获得的投资收益、其他合法收入、清算后的资金可分别进入汇款核验。回台与汇往境外分开查明。"
     scopeNote := "只检验第10条的明文路径，不自行决定收入合法性、清算归属、外汇手续或汇款金额。"
     assumptions := ["其他合法收入与清算后资金按已核定属于投资者且可依法取得的相应类别输入，不从清算开始推定清算完成。"]
     externalFacts := ["投资收益及取得是否合法、其他合法收入、清算后资金、两个去向各自适用的汇款条件。"] },
   remittance⟩

theorem remittance_iff (r l o f t b : FactStatus) :
    let funds := (r = .established ∧ l = .established) ∨ o = .established ∨ f = .established
    ((remittance r l o f t b).1 = .established ↔ funds ∧ t = .established) ∧
    ((remittance r l o f t b).2 = .established ↔ funds ∧ b = .established) := by
  have any (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [remittance, FactStatus.and_eq_established_iff, any]

theorem pending_return (t b : FactStatus) :
    remittance .established .undetermined .negated .negated t b =
      (if t = .negated then .negated else .undetermined,
       if b = .negated then .negated else .undetermined) := by
  cases t <;> cases b <;> decide

theorem liquidation_boundary (f t b : FactStatus) :
    remittance .negated .undetermined .negated f t b = (f.and t, f.and b) := by
  cases f <;> cases t <;> cases b <;> decide

/-- 清算后资金若已确定不是投资收益，汇款成立也推不出第6条第二款的特定路径。 -/
theorem remittance_without_returns (l b : FactStatus) :
    remittance .negated l .negated .established .established b = (.established, b) ∧
    (investment .undetermined .undetermined .undetermined .undetermined .undetermined
      .negated).2 = .negated := by
  cases l <;> cases b <;> decide

theorem reinvestment_without_remittance (a : FactStatus) :
    investment .negated .negated .negated .negated a .established = (a, .established) ∧
    remittance .established .established .negated .negated .negated .negated =
      (.negated, .negated) := by
  cases a <;> decide

example : remittance .negated .undetermined .negated .undetermined .established .negated =
    (.undetermined, .negated) ∧
    remittance .undetermined .undetermined .established .negated .undetermined .established =
    (.undetermined, .established) := by decide

/-! ## NormVerify 类型化规范投影（第5、6、10条） -/

/-- 第5、6、10条规范句及第10条上游遗漏限定枚举。 -/
@[legal_model, legal_non_action] inductive ProceedsNormClause where
  | art5TransferAndInherit
  | art6p1InvestmentForms
  | art6p2ReinvestReturns
  | art10ActorSubject
  | art10LawfulAcquisitionOmitted
  | art10RemitFunds
  deriving DecidableEq, Repr

@[legal_model] def art5NormScope : LegalModel (List ProceedsNormClause) :=
  LegalModel.literal rightsText
    "第5条确立台湾同胞投资者投资财产、工业产权、投资收益和其他合法权益可依法转让和继承。"
    "对应 `CnLawNational.N.Economic.S018.i_6[0]`。"
    [.art5TransferAndInherit]

@[legal_model] def art5NormMap : LegalModel.EnumerationMapping art5NormScope :=
  art5NormScope.mapSingleExplicit
    "台湾同胞投资者投资的财产、工业产权、投资收益和其他合法权益，可以依法转让和继承"
    [.art5TransferAndInherit]

@[norm_projection] def art5NormProj : LegalModel.EnumerationProjection art5NormScope :=
  art5NormMap.statement .permission "台湾同胞投资者"
    (decode := art5NormMap.decodeExact
      "可以依法转让和继承投资的财产、工业产权、投资收益和其他合法权益"
      "台湾同胞投资者投资的财产、工业产权、投资收益和其他合法权益，可以依法转让和继承")

@[legal_model] def art6p1NormScope : LegalModel (List ProceedsNormClause) :=
  LegalModel.literal formsText
    "第6条第1款确立台湾同胞投资者可用货币、实物、工业产权、非专利技术等作为投资。"
    "对应 `CnLawNational.N.Economic.S018.i_7[0]`。"
    [.art6p1InvestmentForms]

@[legal_model] def art6p1NormMap : LegalModel.EnumerationMapping art6p1NormScope :=
  art6p1NormScope.mapSingleExplicit
    "台湾同胞投资者可以用可自由兑换货币、机器设备或者其他实物、工业产权、非专利技术等作为投资"
    [.art6p1InvestmentForms]

@[norm_projection] def art6p1NormProj : LegalModel.EnumerationProjection art6p1NormScope :=
  art6p1NormMap.statement .permission "台湾同胞投资者"
    (decode := art6p1NormMap.decodeWrapped "台湾同胞投资者")

@[legal_model] def art6p2NormScope : LegalModel (List ProceedsNormClause) :=
  LegalModel.literal reinvestText
    "第6条第2款确立台湾同胞投资者可用投资获得的收益进行再投资。"
    "对应 `CnLawNational.N.Economic.S018.i_8[0]`。"
    [.art6p2ReinvestReturns]

@[legal_model] def art6p2NormMap : LegalModel.EnumerationMapping art6p2NormScope :=
  art6p2NormScope.mapSingleExplicit
    "台湾同胞投资者可以用投资获得的收益进行再投资"
    [.art6p2ReinvestReturns]

@[norm_projection] def art6p2NormProj : LegalModel.EnumerationProjection art6p2NormScope :=
  art6p2NormMap.statement .permission "台湾同胞投资者"
    (decode := art6p2NormMap.decodeWrapped "台湾同胞投资者")

@[legal_model] def art10LawfulAcquisitionScope : LegalModel (List ProceedsNormClause) :=
  LegalModel.literal remittanceText
    "第10条“依法获得的”收益取得合法性限定逐字映射（上游 `S018.i_13[0].what` 遗漏该前置限定，不附加 `@[norm_projection]`）。"
    "可执行模型 `remittance` 仍通过 `lawfulReturn` 严格强制核验收益依法取得前提（见 `pending_return`）。"
    [.art10LawfulAcquisitionOmitted]

@[legal_model] def art10LawfulAcquisitionMap :
    LegalModel.EnumerationMapping art10LawfulAcquisitionScope :=
  art10LawfulAcquisitionScope.mapSingleExplicit "依法获得的" [.art10LawfulAcquisitionOmitted]

@[legal_model] def art10NormScope : LegalModel (List ProceedsNormClause) :=
  LegalModel.literal remittanceText
    "第10条已抽取主体与汇回台湾或汇往境外权限（对应 `CnLawNational.N.Economic.S018.i_13[0]` 已抽取字段）。"
    "上游 `i_13[0].what` 未收录“依法获得的”前置限定，该限定由 `art10LawfulAcquisitionMap` 独立逐字映射，保持上游省略可见。"
    [.art10ActorSubject, .art10RemitFunds]

@[legal_model] def art10NormMap : LegalModel.EnumerationMapping art10NormScope :=
  art10NormScope.mapAtoms
    [("台湾同胞投资者", .art10ActorSubject),
     ("投资收益、其他合法收入和清算后的资金，可以依法汇回台湾或者汇往境外", .art10RemitFunds)]

@[norm_projection] def art10NormProj : LegalModel.EnumerationProjection art10NormScope :=
  art10NormMap.statement .permission "台湾同胞投资者"
    (decode := fun text => do
      let afterPre ← text.dropPrefix? "可以依法将"
      let core ← afterPre.toString.dropSuffix? "汇回台湾或者汇往境外"
      let a ← art10NormMap.decode "台湾同胞投资者"
      let b ← art10NormMap.decode (core.toString ++ "，可以依法汇回台湾或者汇往境外")
      return a ++ b)

end CnLaw.Semantics.Economic.CrossStraitInvestment.Proceeds
