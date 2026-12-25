import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 契税的纳税义务发生日、登记查验与登记前退税
《中华人民共和国契税法》2020-08-11 通过，2021-09-01 施行。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193053/content.html

第九条只处理普通权属转移合同和同性质凭证。特殊时点与其他退税依据另核。
-/

namespace CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration
open CnLaw CnLaw.Organization

/-- 两个输入只填经确认适用的依据所对应的日期。日期冲突时不自行设定优先级。 -/
@[legal_model] def accrual :
    LegalModel (Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 9, "1"⟩,
       "契税的纳税义务发生时间，为纳税人签订土地、房屋权属转移合同的当日，或者纳税人取得其他具有土地、房屋权属转移合同性质凭证的当日。"⟩
     methods := [.literal]
     conclusion := "按适用路径取签约或取得同性质凭证当日。两路径均有确证时仅输出共同日期。"
     scopeNote := "限适用依据已核清的普通交易。无日期、路径待查或日期冲突均不作日期结论。"
     externalFacts := ["适用依据及其性质、签订合同和取得凭证的日期。尚未核清适用路径时两项均留空。"] },
   fun contract voucher => match contract, voucher with
     | some c, some v => if c = v then some c else none
     | some c, none => some c
     | none, v => v⟩

theorem single_basis (day : Nat) :
    accrual.expected (some day) none = some day ∧
    accrual.expected none (some day) = some day := by
  exact ⟨rfl, rfl⟩

theorem shared_date (c v d : Nat) :
    accrual.expected (some c) (some v) = some d ↔ c = d ∧ v = d := by
  by_cases h : c = v
  · subst v
    simp [accrual]
  · simp [accrual, h]
    omega

theorem conflict_no_priority (c v : Nat) (h : c ≠ v) :
    accrual.expected (some c) (some v) = none ∧
    accrual.expected (some v) (some c) = none := by
  simp [accrual, h, Ne.symm h]

@[legal_model] def beforeEntry : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 10, "1"⟩,
       "纳税人应当在依法办理土地、房屋权属登记手续前申报缴纳契税。"⟩
     methods := [.literal]
     conclusion := "以申报和缴纳中的较晚时刻核对两者是否都在办理登记手续前完成。"
     scopeNote := "限须申报缴纳且办理登记的情形。两个输入分别为最后完成时刻和办理登记手续时刻。"
     externalFacts := ["同一标尺上两项均完成的较晚时刻、依法办理登记手续时刻，证据不足时留空。"] },
   fun complete entry => match complete, entry with
     | some t, some e => if t < e then .established else .negated
     | _, _ => .undetermined⟩

theorem both_before (filing payment entry : Nat) :
    beforeEntry.expected (some (max filing payment)) (some entry) = .established ↔
      filing < entry ∧ payment < entry := by
  simp only [beforeEntry]
  split <;> simp <;> omega

theorem one_at_entry (a b : Nat) :
    beforeEntry.expected (some (max a b)) (some b) = .negated ∧
    beforeEntry.expected (some (max a b)) (some a) = .negated := by
  simp only [beforeEntry]
  constructor <;> split <;> first | rfl | omega

theorem missing_precision (t : Nat) :
    beforeEntry.expected none (some t) = .undetermined ∧
    beforeEntry.expected (some t) none = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 在办理登记的场景下，查验是否完成与是否应当拒办分别核验。 -/
@[legal_model] structure RegistryResult where
  checkedEvidence : FactStatus
  mustRefuse : FactStatus

@[legal_model] def registry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → RegistryResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 11, "1"⟩,
       "纳税人办理纳税事宜后，税务机关应当开具契税完税凭证。纳税人办理土地、房屋权属登记，不动产登记机构应当查验契税完税、减免税凭证或者有关信息。未按照规定缴纳契税的，不动产登记机构不予办理土地、房屋权属登记。"⟩
     methods := [.literal]
     conclusion := "登记机构查验适用的凭证或有关信息，未按规定缴纳契税须拒办。"
     scopeNote := "只核登记机构的义务。查验与依法履行纳税义务分立，不推出准予登记。"
     externalFacts := ["是否已分别查验适用的完税凭证、减免税凭证、有关信息，是否已按规定缴纳契税（含依法减免的处理）。"] },
   fun paidProof reliefProof information compliance =>
     ⟨paidProof.or (reliefProof.or information), compliance.not⟩⟩

theorem checked_iff (p r i c : FactStatus) :
    (registry.expected p r i c).checkedEvidence = .established ↔
      p = .established ∨ r = .established ∨ i = .established := by
  simp only [registry]
  cases p <;> cases r <;> cases i <;> decide

theorem refusal_iff (p r i c : FactStatus) :
    (registry.expected p r i c).mustRefuse = .established ↔ c = .negated := by
  simp only [registry]
  cases c <;> decide

theorem information_reveals_shortfall :
    (registry.expected .negated .negated .established .negated).checkedEvidence = .established ∧
    (registry.expected .negated .negated .established .negated).mustRefuse = .established := by
  exact ⟨rfl, rfl⟩

theorem relief_and_unresolved_compliance :
    (registry.expected .negated .established .negated .undetermined).checkedEvidence = .established ∧
    (registry.expected .negated .established .negated .undetermined).mustRefuse = .undetermined := by
  exact ⟨rfl, rfl⟩

@[legal_auxiliary "三值析取成立的充要条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 同一权属转移合同或同性质凭证的四种事由。 -/
@[legal_model] structure Grounds where
  neverEffective : FactStatus
  invalid : FactStatus
  revoked : FactStatus
  terminated : FactStatus

@[legal_model] structure RefundResult where
  mayApply : FactStatus
  processApplication : FactStatus

@[legal_model] def refund :
    LegalModel (FactStatus → FactStatus → Grounds → FactStatus → RefundResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 12, "1"⟩,
       "在依法办理土地、房屋权属登记前，权属转移合同、权属转移合同性质凭证不生效、无效、被撤销或者被解除的，纳税人可以向税务机关申请退还已缴纳的税款，税务机关应当依法办理。"⟩
     methods := [.literal]
     conclusion := "登记前发生任一规定事由且存在已缴税款时可申请退还，提出该申请后税务机关应当依法办理。"
     scopeNote := "仅核本条路径，不排除其他退税依据，不判断实际退付。"
     externalFacts := ["相关事由是否在依法办理登记前发生、可供退还的已缴税款、同一合同或凭证的法律状态和实际申请事实。"] },
   fun prior paid g filed =>
     let ground := (g.neverEffective.or g.invalid).or (g.revoked.or g.terminated)
     let eligible := prior.and (paid.and ground)
     ⟨eligible, eligible.and filed⟩⟩

theorem application_iff (b p f : FactStatus) (g : Grounds) :
    (refund.expected b p g f).mayApply = .established ↔
      b = .established ∧ p = .established ∧
      ((g.neverEffective = .established ∨ g.invalid = .established) ∨
       (g.revoked = .established ∨ g.terminated = .established)) := by
  simp only [refund, FactStatus.and_eq_established_iff, either]

theorem processing_iff (b p f : FactStatus) (g : Grounds) :
    (refund.expected b p g f).processApplication = .established ↔
      (refund.expected b p g f).mayApply = .established ∧ f = .established := by
  exact FactStatus.and_eq_established_iff _ _

theorem termination_before_filing :
    let g : Grounds := ⟨.negated, .negated, .negated, .established⟩
    (refund.expected .established .established g .negated).mayApply = .established ∧
    (refund.expected .established .established g .negated).processApplication = .negated := by
  exact ⟨rfl, rfl⟩

theorem registration_boundary :
    let g : Grounds := ⟨.negated, .negated, .established, .negated⟩
    (refund.expected .negated .established g .established).mayApply = .negated ∧
    (refund.expected .undetermined .established g .established).mayApply = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem no_payment (g : Grounds) (f : FactStatus) :
    (refund.expected .established .negated g f).mayApply = .negated := by
  rfl

/-! ## 逐条机器核验投影（第9–12条） -/

@[legal_model, legal_non_action] inductive DeedTaxRegNormClause where
  | art9p1AccrualTime
  | art10p1DeclareAndPayBeforeReg
  | art11p1TaxCertificate
  | art11p1RegistryCheck
  | art11p1RegistryRefusal
  | art12p1RefundApplicationRight
  | art12p1TaxAuthorityProcessRefund
  deriving DecidableEq, Repr

@[legal_model] def art9p1Model : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 9) "1"
    "契税的纳税义务发生时间，为纳税人签订土地、房屋权属转移合同的当日，或者纳税人取得其他具有土地、房屋权属转移合同性质凭证的当日。").literalModel
    "第9条界定契税纳税义务发生时间。"
    "仅核对第9条第1款。"
    [.art9p1AccrualTime]

@[legal_model] def art9p1Mapping : LegalModel.EnumerationMapping art9p1Model :=
  art9p1Model.mapSingleExplicit
    "契税的纳税义务发生时间，为纳税人签订土地、房屋权属转移合同的当日，或者纳税人取得其他具有土地、房屋权属转移合同性质凭证的当日"
    [.art9p1AccrualTime]

-- 说明：条文“为纳税人签订……”中的“为”系判断系词，纳税人为签约/取证的积极行为主体，上游定义记录忠实。
@[norm_projection] def art9p1Projection : LegalModel.EnumerationProjection art9p1Model :=
  art9p1Mapping.statement .composition "纳税人"
    (decode := art9p1Mapping.decodeExact
      "契税的纳税义务发生时间为签订土地、房屋权属转移合同的当日，或者取得其他具有土地、房屋权属转移合同性质凭证的当日"
      "契税的纳税义务发生时间，为纳税人签订土地、房屋权属转移合同的当日，或者纳税人取得其他具有土地、房屋权属转移合同性质凭证的当日")
    (territorialScope := some "契税纳税义务发生时间的确定")
    (proceduralTiming := some "签订土地、房屋权属转移合同的当日，或者取得其他具有土地、房屋权属转移合同性质凭证的当日")

@[legal_model] def art10p1Model : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 10) "1"
    "纳税人应当在依法办理土地、房屋权属登记手续前申报缴纳契税。").literalModel
    "第10条规定纳税人在办理权属登记手续前申报缴纳契税的义务。"
    "仅核对第10条第1款。"
    [.art10p1DeclareAndPayBeforeReg]

@[legal_model] def art10p1Mapping : LegalModel.EnumerationMapping art10p1Model :=
  art10p1Model.mapSingleExplicit "纳税人应当在依法办理土地、房屋权属登记手续前申报缴纳契税"
    [.art10p1DeclareAndPayBeforeReg]

@[norm_projection] def art10p1Projection : LegalModel.EnumerationProjection art10p1Model :=
  art10p1Mapping.statement .duty "纳税人"
    (decode := art10p1Mapping.decodeExact
      "申报缴纳契税"
      "纳税人应当在依法办理土地、房屋权属登记手续前申报缴纳契税")
    (prerequisites := ["在依法办理土地、房屋权属登记手续前"])
    (proceduralTiming := some "办理权属登记手续前")

@[legal_model] def art11p1FullTextModel : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 11) "1"
    "纳税人办理纳税事宜后，税务机关应当开具契税完税凭证。纳税人办理土地、房屋权属登记，不动产登记机构应当查验契税完税、减免税凭证或者有关信息。未按照规定缴纳契税的，不动产登记机构不予办理土地、房屋权属登记。").literalModel
    "第11条整款三句逐字映射。"
    "覆盖第11条第1款完税凭证开具、登记查验与未缴拒办三句。"
    [.art11p1TaxCertificate, .art11p1RegistryCheck, .art11p1RegistryRefusal]

@[legal_model] def art11p1FullTextMapping : LegalModel.EnumerationMapping art11p1FullTextModel :=
  art11p1FullTextModel.mapAtoms
    [ ("纳税人办理纳税事宜后，税务机关应当开具契税完税凭证。", .art11p1TaxCertificate)
    , ("纳税人办理土地、房屋权属登记，不动产登记机构应当查验契税完税、减免税凭证或者有关信息。", .art11p1RegistryCheck)
    , ("未按照规定缴纳契税的，不动产登记机构不予办理土地、房屋权属登记。", .art11p1RegistryRefusal) ]

@[legal_model] def art11p1Sent1Model : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 11) "1"
    "纳税人办理纳税事宜后，税务机关应当开具契税完税凭证。").literalModel
    "第11条第1句规定税务机关开具契税完税凭证的义务。"
    "仅核对第11条第1句。"
    [.art11p1TaxCertificate]

@[legal_model] def art11p1Sent1Mapping : LegalModel.EnumerationMapping art11p1Sent1Model :=
  art11p1Sent1Model.mapSingleExplicit "纳税人办理纳税事宜后，税务机关应当开具契税完税凭证"
    [.art11p1TaxCertificate]

@[norm_projection] def art11p1Sent1Projection : LegalModel.EnumerationProjection art11p1Sent1Model :=
  art11p1Sent1Mapping.statement .duty "税务机关"
    (decode := art11p1Sent1Mapping.decodeExact
      "开具契税完税凭证"
      "纳税人办理纳税事宜后，税务机关应当开具契税完税凭证")
    (prerequisites := ["纳税人办理纳税事宜后"])

@[legal_model] def art11p1Sent2Model : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 11) "1"
    "纳税人办理土地、房屋权属登记，不动产登记机构应当查验契税完税、减免税凭证或者有关信息。").literalModel
    "第11条第2句规定不动产登记机构查验完税、减免税凭证或有关信息的义务。"
    "仅核对第11条第2句。"
    [.art11p1RegistryCheck]

@[legal_model] def art11p1Sent2Mapping : LegalModel.EnumerationMapping art11p1Sent2Model :=
  art11p1Sent2Model.mapSingleExplicit
    "纳税人办理土地、房屋权属登记，不动产登记机构应当查验契税完税、减免税凭证或者有关信息"
    [.art11p1RegistryCheck]

@[norm_projection] def art11p1Sent2Projection : LegalModel.EnumerationProjection art11p1Sent2Model :=
  art11p1Sent2Mapping.statement .duty "不动产登记机构"
    (decode := art11p1Sent2Mapping.decodeExact
      "查验契税完税、减免税凭证或者有关信息"
      "纳税人办理土地、房屋权属登记，不动产登记机构应当查验契税完税、减免税凭证或者有关信息")
    (prerequisites := ["纳税人办理土地、房屋权属登记"])

@[legal_model] def art11p1Sent3Model : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 11) "1"
    "未按照规定缴纳契税的，不动产登记机构不予办理土地、房屋权属登记。").literalModel
    "第11条第3句规定未按规定缴纳契税时不动产登记机构不予办理权属登记。"
    "仅核对第11条第3句。"
    [.art11p1RegistryRefusal]

@[legal_model] def art11p1Sent3Mapping : LegalModel.EnumerationMapping art11p1Sent3Model :=
  art11p1Sent3Model.mapSingleExplicit
    "未按照规定缴纳契税的，不动产登记机构不予办理土地、房屋权属登记"
    [.art11p1RegistryRefusal]

@[norm_projection] def art11p1Sent3Projection : LegalModel.EnumerationProjection art11p1Sent3Model :=
  art11p1Sent3Mapping.statement .prohibition "不动产登记机构"
    (decode := art11p1Sent3Mapping.decodeExact
      "不予办理土地、房屋权属登记"
      "未按照规定缴纳契税的，不动产登记机构不予办理土地、房屋权属登记")
    (prerequisites := ["未按照规定缴纳契税"])

-- 第12条：拆分纳税人退税申请权（前缀）与税务机关依法办理义务（尾句），使两条上游记录独立核验互不遮蔽。
@[legal_model] def art12p1RightModel : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 12) "1"
    "在依法办理土地、房屋权属登记前，权属转移合同、权属转移合同性质凭证不生效、无效、被撤销或者被解除的，纳税人可以向税务机关申请退还已缴纳的税款，税务机关应当依法办理。").literalModel
    "第12条前半句规定权属登记前合同失效时纳税人申请退税的权利。"
    "仅核对第12条纳税人退税申请权记录。"
    [.art12p1RefundApplicationRight]

@[legal_model] def art12p1RightMapping : LegalModel.EnumerationMapping art12p1RightModel :=
  art12p1RightModel.mapSingleExplicit
    "在依法办理土地、房屋权属登记前，权属转移合同、权属转移合同性质凭证不生效、无效、被撤销或者被解除的，纳税人可以向税务机关申请退还已缴纳的税款"
    [.art12p1RefundApplicationRight]

@[norm_projection] def art12p1RightProjection : LegalModel.EnumerationProjection art12p1RightModel :=
  art12p1RightMapping.statement .right "纳税人"
    (decode := art12p1RightMapping.decodeExact
      "向税务机关申请退还已缴纳的税款"
      "在依法办理土地、房屋权属登记前，权属转移合同、权属转移合同性质凭证不生效、无效、被撤销或者被解除的，纳税人可以向税务机关申请退还已缴纳的税款")
    (prerequisites := ["在依法办理土地、房屋权属登记前", "权属转移合同、权属转移合同性质凭证不生效、无效、被撤销或者被解除"])

@[legal_model] def art12p1DutyModel : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 12) "1"
    "税务机关应当依法办理。").literalModel
    "第12条尾句规定税务机关依法办理退税的义务。"
    "仅核对第12条税务机关依法办理退税记录。"
    [.art12p1TaxAuthorityProcessRefund]

@[legal_model] def art12p1DutyMapping : LegalModel.EnumerationMapping art12p1DutyModel :=
  art12p1DutyModel.mapSingleExplicit "税务机关应当依法办理" [.art12p1TaxAuthorityProcessRefund]

@[norm_projection] def art12p1DutyProjection : LegalModel.EnumerationProjection art12p1DutyModel :=
  art12p1DutyMapping.statement .duty "税务机关"
    (decode := art12p1DutyMapping.decodeExact "依法办理退税" "税务机关应当依法办理")
    (prerequisites := ["纳税人申请退还已缴纳的税款"])

@[legal_model] def art12p1FullTextModel : LegalModel (List DeedTaxRegNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 12) "1"
    "在依法办理土地、房屋权属登记前，权属转移合同、权属转移合同性质凭证不生效、无效、被撤销或者被解除的，纳税人可以向税务机关申请退还已缴纳的税款，税务机关应当依法办理。").literalModel
    "第12条整款逐字映射。"
    "覆盖第12条退税申请权与税务机关依法办理义务两分句。"
    [.art12p1RefundApplicationRight, .art12p1TaxAuthorityProcessRefund]

@[legal_model] def art12p1FullTextMapping : LegalModel.EnumerationMapping art12p1FullTextModel :=
  art12p1FullTextModel.mapAtoms
    [ ("在依法办理土地、房屋权属登记前，权属转移合同、权属转移合同性质凭证不生效、无效、被撤销或者被解除的，纳税人可以向税务机关申请退还已缴纳的税款，", .art12p1RefundApplicationRight)
    , ("税务机关应当依法办理。", .art12p1TaxAuthorityProcessRefund) ]

end CnLaw.Semantics.Economic.Taxation.DeedTaxRegistration
