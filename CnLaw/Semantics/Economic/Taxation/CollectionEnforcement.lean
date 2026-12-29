import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Economic.TaxCollection.Procedure

/-!
# 税收征收管理：核定、保全、强制执行、税务检查与主要罚则

本模块覆盖《中华人民共和国税收征收管理法》（`cn_05_012`，2015 年 4 月 24 日修正施行）
第 37、42、43、44、45、48、54、59、60、62、63、64、65、66、67、68、70、73、86 条。
第 35、38、39、40 条统一由 `CnLaw.Semantics.Economic.TaxCollection.Procedure` 建模并登记，本模块不重复建立同条模型。
只对条文明文规定的核定权、税收保全、强制执行、税收优先、税务检查与罚款幅度边界作形式化核验；
是否实际违法、损失金额、责任人身份、批准文件真实性以及情节严重程度等仍留作外部事实。
金额统一以人民币分为整数单位；比例和倍数直接按条文整数计算，不作浮点换算。
-/

namespace CnLaw.Semantics.Economic.Taxation

open CnLaw CnLaw.Organization

/-! ## 第37条：未登记及临时经营纳税人的核定、扣押与抵缴 -/

@[legal_source] def art37p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 37, "1"⟩
  quotation := "对未按照规定办理税务登记的从事生产、经营的纳税人以及临时从事经营的纳税人，由税务机关核定其应纳税额，责令缴纳；不缴纳的，税务机关可以扣押其价值相当于应纳税款的商品、货物。扣押后缴纳应纳税款的，税务机关必须立即解除扣押，并归还所扣押的商品、货物；扣押后仍不缴纳应纳税款的，经县以上税务局（分局）局长批准，依法拍卖或者变卖所扣押的商品、货物，以拍卖或者变卖所得抵缴税款。"

@[legal_model] def unregisteredBusinessAssessmentDuty : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "未按规定办理税务登记而从事生产经营的纳税人，或者临时从事经营的纳税人，由税务机关核定应纳税额并责令缴纳。"
     scopeNote := "只核验两类主体之一是否出现；是否属于应登记而未登记或者临时经营留作外部事实。"
     externalFacts := ["纳税人是否未按规定办理税务登记；是否属于临时从事经营。"] },
   fun unregistered temporary =>
     if unregistered || temporary then .established else .negated⟩

@[legal_model] def unregisteredSeizureAllowed : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "属于第37条前段两类纳税人且不缴纳应纳税款时，税务机关可以扣押其价值相当于应纳税款的商品、货物。"
     scopeNote := "只核验主体范围与不缴纳两个条件；扣押财物价值是否相当于应纳税款留作外部事实。"
     externalFacts := ["主体是否属于未登记生产经营纳税人或临时经营纳税人；是否不缴纳应纳税款；扣押财物价值是否相当于应纳税款。"] },
   fun coveredSubject refusesPayment =>
     if coveredSubject && refusesPayment then .established else .negated⟩

@[legal_model] def seizureReleaseAfterPayment : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "扣押后缴纳应纳税款的，税务机关必须立即解除扣押并归还所扣押的商品、货物。"
     scopeNote := "只核验扣押已经发生且事后缴纳应纳税款两个条件；是否属于立即解除以及财物原状返还留作外部事实。"
     externalFacts := ["是否已实施扣押；扣押后是否缴纳应纳税款。"] },
   fun seized paidAfter =>
     if seized && paidAfter then .established else .negated⟩

@[legal_model] def seizureAuctionAfterApproval : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art37p1
     methods := [.literal]
     conclusion := "扣押后仍不缴纳应纳税款的，经县以上税务局（分局）局长批准，税务机关可以依法拍卖或者变卖所扣押的商品、货物。"
     scopeNote := "只核验逾期仍不缴纳与县以上税务局（分局）局长批准两个前提；拍卖变卖是否依法以及抵缴数额留作外部事实。"
     externalFacts := ["扣押后是否仍不缴纳应纳税款；是否经县以上税务局（分局）局长批准。"] },
   fun stillUnpaid approved =>
     if stillUnpaid && approved then .established else .negated⟩

theorem unregistered_assessment_triggered : unregisteredBusinessAssessmentDuty.expected true false = .established := rfl
theorem temporary_business_assessment_triggered : unregisteredBusinessAssessmentDuty.expected false true = .established := rfl
theorem no_unregistered_or_temporary_no_assessment : unregisteredBusinessAssessmentDuty.expected false false = .negated := rfl
theorem both_unregistered_and_temporary_assessment : unregisteredBusinessAssessmentDuty.expected true true = .established := rfl
theorem seizure_allowed_when_refusing_payment : unregisteredSeizureAllowed.expected true true = .established := rfl
theorem no_seizure_outside_subjects : unregisteredSeizureAllowed.expected false true = .negated := rfl
theorem no_seizure_when_payment_made : unregisteredSeizureAllowed.expected true false = .negated := rfl
theorem release_required_after_payment : seizureReleaseAfterPayment.expected true true = .established := rfl
theorem no_release_required_without_seizure : seizureReleaseAfterPayment.expected false true = .negated := rfl
theorem no_release_required_without_payment : seizureReleaseAfterPayment.expected true false = .negated := rfl
theorem auction_allowed_with_approval : seizureAuctionAfterApproval.expected true true = .established := rfl
theorem auction_denied_without_approval : seizureAuctionAfterApproval.expected true false = .negated := rfl
theorem auction_denied_when_paid : seizureAuctionAfterApproval.expected false true = .negated := rfl

/-! ## 第42条：法定权限程序与生活必需品禁止查封扣押 -/

@[legal_source] def art42p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 42, "1"⟩
  quotation := "税务机关采取税收保全措施和强制执行措施必须依照法定权限和法定程序，不得查封、扣押纳税人个人及其所扶养家属维持生活必需的住房和用品。"

@[legal_model] def lawfulPreservationOrEnforcement : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art42p1
     methods := [.literal]
     conclusion := "税收保全或者强制执行遵守法定权限和法定程序，且不涉及个人及其所扶养家属维持生活必需的住房和用品的，符合第42条要求。"
     scopeNote := "只核验是否遵守法定权限程序以及标的是否为生活必需住房用品两个条件；具体权限和程序内容留作外部事实。"
     externalFacts := ["是否依照法定权限和法定程序；标的是否为纳税人个人及其所扶养家属维持生活必需的住房和用品。"] },
   fun statutory necessary =>
     if statutory && !necessary then .established else .negated⟩

theorem lawful_measure_when_statutory_and_non_necessary :
    lawfulPreservationOrEnforcement.expected true false = .established := rfl
theorem unlawful_measure_when_not_statutory :
    lawfulPreservationOrEnforcement.expected false false = .negated := rfl
theorem unlawful_measure_when_necessary_item :
    lawfulPreservationOrEnforcement.expected true true = .negated := rfl
theorem unlawful_measure_when_both_fail :
    lawfulPreservationOrEnforcement.expected false true = .negated := rfl

/-! ## 第43条：违法或者不当保全、强制执行的赔偿责任 -/

@[legal_source] def art43p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 43, "1"⟩
  quotation := "税务机关滥用职权违法采取税收保全措施、强制执行措施，或者采取税收保全措施、强制执行措施不当，使纳税人、扣缴义务人或者纳税担保人的合法权益遭受损失的，应当依法承担赔偿责任。"

@[legal_model] def unlawfulMeasureCompensation : LegalModel (Bool → Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art43p1
     methods := [.literal]
     conclusion := "税务机关滥用职权违法采取或者不当采取税收保全、强制执行措施，使纳税人、扣缴义务人或者纳税担保人合法权益遭受损失的，应当依法承担赔偿责任。"
     scopeNote := "只核验受保护主体、滥用职权或者措施不当、损失三项要素的组合；过错程度、因果关系和赔偿数额留作外部事实。"
     externalFacts := ["权利主体是否属于纳税人、扣缴义务人或者纳税担保人；是否存在滥用职权违法采取或者措施不当；合法权益是否遭受损失。"] },
   fun protectedSubject abusive improper loss =>
     if protectedSubject && (abusive || improper) && loss then .established else .negated⟩

theorem compensation_for_abusive_measure :
    unlawfulMeasureCompensation.expected true true false true = .established := rfl
theorem compensation_for_improper_measure :
    unlawfulMeasureCompensation.expected true false true true = .established := rfl
theorem no_compensation_without_abuse_or_improper :
    unlawfulMeasureCompensation.expected true false false true = .negated := rfl
theorem no_compensation_without_loss :
    unlawfulMeasureCompensation.expected true true true false = .negated := rfl
theorem no_compensation_for_unprotected_subject :
    unlawfulMeasureCompensation.expected false true true true = .negated := rfl

/-! ## 第44条：欠税纳税人出境清税与阻止出境 -/

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 44, "1"⟩
  quotation := "欠缴税款的纳税人或者他的法定代表人需要出境的，应当在出境前向税务机关结清应纳税款、滞纳金或者提供担保。未结清税款、滞纳金，又不提供担保的，税务机关可以通知出境管理机关阻止其出境。"

@[legal_model] def exitTaxClearanceDuty : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art44p1
     methods := [.literal]
     conclusion := "欠缴税款的纳税人或者其法定代表人需要出境的，应当在出境前结清税款、滞纳金或者提供担保。"
     scopeNote := "只核验欠缴税款与需要出境两个条件是否同时成立；具体欠税金额和身份关系留作外部事实。"
     externalFacts := ["是否欠缴税款；纳税人或者其法定代表人是否需要出境。"] },
   fun owesTax needsExit =>
     if owesTax && needsExit then .established else .negated⟩

@[legal_model] def exitBlockNoticeAllowed : LegalModel (Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art44p1
     methods := [.literal]
     conclusion := "欠缴税款的纳税人或者其法定代表人需要出境，未结清税款、滞纳金又不提供担保的，税务机关可以通知出境管理机关阻止其出境。"
     scopeNote := "只核验欠税、需要出境以及未结清且未提供担保三个条件；通知出境管理机关的具体执行留作外部事实。"
     externalFacts := ["是否欠缴税款且需要出境；是否未结清税款、滞纳金且未提供担保。"] },
   fun owesTax needsExit settledOrGuaranteed =>
     if owesTax && needsExit && !settledOrGuaranteed then .established else .negated⟩

theorem exit_clearance_duty_triggered : exitTaxClearanceDuty.expected true true = .established := rfl
theorem no_exit_clearance_duty_without_arrears : exitTaxClearanceDuty.expected false true = .negated := rfl
theorem no_exit_clearance_duty_without_exit : exitTaxClearanceDuty.expected true false = .negated := rfl
theorem exit_block_allowed_when_unsettled : exitBlockNoticeAllowed.expected true true false = .established := rfl
theorem exit_block_denied_when_settled : exitBlockNoticeAllowed.expected true true true = .negated := rfl
theorem exit_block_denied_without_arrears : exitBlockNoticeAllowed.expected false true false = .negated := rfl
theorem exit_block_denied_without_exit_need : exitBlockNoticeAllowed.expected true false false = .negated := rfl

/-! ## 第45条：税收优先权与欠税公告 -/

@[legal_source] def art45p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 45, "1"⟩
  quotation := "税务机关征收税款，税收优先于无担保债权，法律另有规定的除外；纳税人欠缴的税款发生在纳税人以其财产设定抵押、质押或者纳税人的财产被留置之前的，税收应当先于抵押权、质权、留置权执行。"

@[legal_source] def art45p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 45, "2"⟩
  quotation := "纳税人欠缴税款，同时又被行政机关决定处以罚款、没收违法所得的，税收优先于罚款、没收违法所得。"

@[legal_source] def art45p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 45, "3"⟩
  quotation := "税务机关应当对纳税人欠缴税款的情况定期予以公告。"

@[legal_model] def taxPriorityOverUnsecuredClaim : LegalModel (Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art45p1
     methods := [.literal]
     conclusion := "税务机关征收税款时，税收优先于无担保债权；法律另有规定的除外。"
     scopeNote := "只核验税款征收、无担保债权和法律例外三项条件；债权关系与例外规定是否成立留作外部事实。"
     externalFacts := ["是否存在税款征收；是否存在无担保债权；是否存在法律另有规定。"] },
   fun taxClaim unsecuredClaim statutoryException =>
     if taxClaim && unsecuredClaim && !statutoryException then .established else .negated⟩

@[legal_model] def taxPriorityOverSecurityInterests : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art45p1
     methods := [.literal]
     conclusion := "欠缴税款发生在财产设定抵押、质押或者被留置之前的，税收先于抵押权、质权、留置权执行。"
     scopeNote := "只核验欠税发生时间和担保物权存在两个条件；具体设权时间和担保类型留作外部事实。"
     externalFacts := ["欠缴税款是否发生在设定抵押、质押或者财产被留置之前；是否存在相应担保物权。"] },
   fun arrearsBeforeSecurity securityInterestExists =>
     if arrearsBeforeSecurity && securityInterestExists then .established else .negated⟩

@[legal_model] def taxPriorityOverFineOrConfiscation : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art45p2
     methods := [.literal]
     conclusion := "纳税人欠缴税款，同时又被行政机关决定处以罚款、没收违法所得的，税收优先于罚款、没收违法所得。"
     scopeNote := "只核验欠缴税款与罚款、没收违法所得决定同时存在两个条件；行政决定效力留作外部事实。"
     externalFacts := ["是否欠缴税款；是否同时被行政机关决定处以罚款或者没收违法所得。"] },
   fun taxArrears fineOrConfiscation =>
     if taxArrears && fineOrConfiscation then .established else .negated⟩

@[legal_model] def taxArrearsPublicationDuty : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art45p3
     methods := [.literal]
     conclusion := "税务机关应当对纳税人欠缴税款的情况定期予以公告。"
     scopeNote := "只核验是否存在欠缴税款情形；公告频次和方式留作外部事实。"
     externalFacts := ["纳税人是否存在欠缴税款情况。"] },
   fun hasArrears => if hasArrears then .established else .negated⟩

theorem tax_priority_over_unsecured_claim :
    taxPriorityOverUnsecuredClaim.expected true true false = .established := rfl
theorem no_priority_when_statutory_exception :
    taxPriorityOverUnsecuredClaim.expected true true true = .negated := rfl
theorem no_priority_without_unsecured_claim :
    taxPriorityOverUnsecuredClaim.expected true false false = .negated := rfl
theorem no_priority_without_tax_claim :
    taxPriorityOverUnsecuredClaim.expected false true false = .negated := rfl
theorem tax_priority_over_prior_security_interest :
    taxPriorityOverSecurityInterests.expected true true = .established := rfl
theorem no_priority_after_security_interest :
    taxPriorityOverSecurityInterests.expected false true = .negated := rfl
theorem no_priority_without_security_interest :
    taxPriorityOverSecurityInterests.expected true false = .negated := rfl
theorem tax_priority_over_fine_or_confiscation :
    taxPriorityOverFineOrConfiscation.expected true true = .established := rfl
theorem no_priority_without_arrears : taxPriorityOverFineOrConfiscation.expected false true = .negated := rfl
theorem no_priority_without_fine_or_confiscation : taxPriorityOverFineOrConfiscation.expected true false = .negated := rfl
theorem arrears_publication_required : taxArrearsPublicationDuty.expected true = .established := rfl
theorem no_arrears_no_publication_duty : taxArrearsPublicationDuty.expected false = .negated := rfl

/-! ## 第48条：合并、分立时的报告、缴清与责任承继 -/

@[legal_source] def art48p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 48, "1"⟩
  quotation := "纳税人有合并、分立情形的，应当向税务机关报告，并依法缴清税款。纳税人合并时未缴清税款的，应当由合并后的纳税人继续履行未履行的纳税义务；纳税人分立时未缴清税款的，分立后的纳税人对未履行的纳税义务应当承担连带责任。"

@[legal_model] def mergerDivisionReportAndPaymentDuty : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art48p1
     methods := [.literal]
     conclusion := "纳税人有合并、分立情形的，应当向税务机关报告并依法缴清税款。"
     scopeNote := "只核验是否发生合并或者分立情形；报告方式和缴清程序留作外部事实。"
     externalFacts := ["纳税人是否发生合并或者分立情形。"] },
   fun mergerOrDivision => if mergerOrDivision then .established else .negated⟩

@[legal_model] def mergerSuccessorLiability : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art48p1
     methods := [.literal]
     conclusion := "纳税人合并时未缴清税款的，由合并后的纳税人继续履行未履行的纳税义务。"
     scopeNote := "只核验合并情形与合并时未缴清税款两个条件；合并后主体存续及欠税金额留作外部事实。"
     externalFacts := ["是否发生合并；合并时是否未缴清税款。"] },
   fun isMerger unpaidAtMerger =>
     if isMerger && unpaidAtMerger then .established else .negated⟩

@[legal_model] def divisionJointLiability : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art48p1
     methods := [.literal]
     conclusion := "纳税人分立时未缴清税款的，分立后的纳税人对未履行的纳税义务承担连带责任。"
     scopeNote := "只核验分立情形与分立时未缴清税款两个条件；分立后主体范围和连带责任追偿留作外部事实。"
     externalFacts := ["是否发生分立；分立时是否未缴清税款。"] },
   fun isDivision unpaidAtDivision =>
     if isDivision && unpaidAtDivision then .established else .negated⟩

theorem merger_division_report_duty_triggered :
    mergerDivisionReportAndPaymentDuty.expected true = .established := rfl
theorem no_merger_division_duty_without_event :
    mergerDivisionReportAndPaymentDuty.expected false = .negated := rfl
theorem merger_successor_liability_triggered :
    mergerSuccessorLiability.expected true true = .established := rfl
theorem no_merger_liability_without_merger :
    mergerSuccessorLiability.expected false true = .negated := rfl
theorem no_merger_liability_when_tax_paid :
    mergerSuccessorLiability.expected true false = .negated := rfl
theorem division_joint_liability_triggered :
    divisionJointLiability.expected true true = .established := rfl
theorem no_division_liability_without_division :
    divisionJointLiability.expected false true = .negated := rfl
theorem no_division_liability_when_tax_paid :
    divisionJointLiability.expected true false = .negated := rfl

/-! ## 第54条：税务检查权限、存款账户查询审批与资料用途限制 -/

@[legal_source] def art54p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1"⟩
  quotation := "税务机关有权进行下列税务检查：\n（一）检查纳税人的帐簿、记帐凭证、报表和有关资料，检查扣缴义务人代扣代缴、代收代缴税款帐簿、记帐凭证和有关资料；\n（二）到纳税人的生产、经营场所和货物存放地检查纳税人应纳税的商品、货物或者其他财产，检查扣缴义务人与代扣代缴、代收代缴税款有关的经营情况；\n（三）责成纳税人、扣缴义务人提供与纳税或者代扣代缴、代收代缴税款有关的文件、证明材料和有关资料；\n（四）询问纳税人、扣缴义务人与纳税或者代扣代缴、代收代缴税款有关的问题和情况；\n（五）到车站、码头、机场、邮政企业及其分支机构检查纳税人托运、邮寄应纳税商品、货物或者其他财产的有关单据、凭证和有关资料；\n（六）经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户。税务机关在调查税收违法案件时，经设区的市、自治州以上税务局（分局）局长批准，可以查询案件涉嫌人员的储蓄存款。税务机关查询所获得的资料，不得用于税收以外的用途。"

@[legal_model] def inspectionCategoryCovered : LegalModel (Bool → Bool → Bool → Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art54p1
     methods := [.literal]
     conclusion := "第54条列举六类税务检查事项；属于其中任一类的检查事项落入本条税务检查权限范围。"
     scopeNote := "只核验检查事项类别是否属于六类之一；第六类存款账户查询的批准与许可证明由本模块其他规则单独核验。"
     externalFacts := ["拟实施的检查事项属于六类中的哪一类。"] },
   fun books premises documents inquiries transport bankAccounts =>
     if books || premises || documents || inquiries || transport || bankAccounts then .established else .negated⟩

@[legal_model] def ordinaryBankAccountInquiryAllowed : LegalModel (Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art54p1
     methods := [.literal]
     conclusion := "经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，可以查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户。"
     scopeNote := "只核验主体范围、批准层级和统一格式许可证明三项条件；帐户信息和金融机构配合情况留作外部事实。"
     externalFacts := ["主体是否为从事生产经营的纳税人或者扣缴义务人；是否经县以上税务局（分局）局长批准；是否持有全国统一格式的检查存款帐户许可证明。"] },
   fun coveredSubject countyApproval unifiedPermit =>
     if coveredSubject && countyApproval && unifiedPermit then .established else .negated⟩

@[legal_model] def suspectedCaseSavingsInquiryAllowed : LegalModel (Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art54p1
     methods := [.literal]
     conclusion := "税务机关调查税收违法案件时，经设区的市、自治州以上税务局（分局）局长批准，可以查询案件涉嫌人员的储蓄存款。"
     scopeNote := "只核验案件调查、审批层级和涉嫌人员储蓄存款三项条件；案件性质及涉嫌人员范围留作外部事实。"
     externalFacts := ["是否在调查税收违法案件；是否经设区的市、自治州以上税务局（分局）局长批准；是否属于案件涉嫌人员储蓄存款。"] },
   fun investigatingCase prefectureApproval suspectSavings =>
     if investigatingCase && prefectureApproval && suspectSavings then .established else .negated⟩

@[legal_model] def inspectionDataUseLawful : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art54p1
     methods := [.literal]
     conclusion := "税务机关查询所获得的资料应当用于税收用途，不得用于税收以外用途；将查询资料用于税收以外用途的，违反本条禁止性规定。"
     scopeNote := "只核验查询资料是否被用于税收以外用途；资料范围和实际用途认定留作外部事实。采用合规极性：未用于税收以外用途时返回 established，用于税收以外用途时返回 negated。"
     externalFacts := ["查询所获得的资料是否被用于税收以外的用途。"] },
   fun usedOutsideTax => if usedOutsideTax then .negated else .established⟩

theorem inspection_books_category : inspectionCategoryCovered.expected true false false false false false = .established := rfl
theorem inspection_premises_category : inspectionCategoryCovered.expected false true false false false false = .established := rfl
theorem inspection_documents_category : inspectionCategoryCovered.expected false false true false false false = .established := rfl
theorem inspection_inquiries_category : inspectionCategoryCovered.expected false false false true false false = .established := rfl
theorem inspection_transport_category : inspectionCategoryCovered.expected false false false false true false = .established := rfl
theorem inspection_bank_accounts_category : inspectionCategoryCovered.expected false false false false false true = .established := rfl
theorem inspection_no_category_denied : inspectionCategoryCovered.expected false false false false false false = .negated := rfl
theorem all_inspection_categories_covered : inspectionCategoryCovered.expected true true true true true true = .established := rfl
theorem ordinary_bank_inquiry_allowed : ordinaryBankAccountInquiryAllowed.expected true true true = .established := rfl
theorem ordinary_bank_inquiry_denied_subject : ordinaryBankAccountInquiryAllowed.expected false true true = .negated := rfl
theorem ordinary_bank_inquiry_denied_approval : ordinaryBankAccountInquiryAllowed.expected true false true = .negated := rfl
theorem ordinary_bank_inquiry_denied_permit : ordinaryBankAccountInquiryAllowed.expected true true false = .negated := rfl
theorem suspect_savings_inquiry_allowed : suspectedCaseSavingsInquiryAllowed.expected true true true = .established := rfl
theorem suspect_savings_inquiry_denied_case : suspectedCaseSavingsInquiryAllowed.expected false true true = .negated := rfl
theorem suspect_savings_inquiry_denied_approval : suspectedCaseSavingsInquiryAllowed.expected true false true = .negated := rfl
theorem suspect_savings_inquiry_denied_target : suspectedCaseSavingsInquiryAllowed.expected true true false = .negated := rfl
theorem tax_use_lawful : inspectionDataUseLawful.expected false = .established := rfl
theorem non_tax_use_violates : inspectionDataUseLawful.expected true = .negated := rfl

/-! ## 第59条：税务检查证件出示、拒绝检查权与保密责任 -/

@[legal_source] def art59p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 59, "1"⟩
  quotation := "税务机关派出的人员进行税务检查时，应当出示税务检查证和税务检查通知书，并有责任为被检查人保守秘密；未出示税务检查证和税务检查通知书的，被检查人有权拒绝检查。"

@[legal_model] def refusalRightOnCredentialsMissing : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art59p1
     methods := [.literal]
     conclusion := "税务检查人员未同时出示税务检查证和税务检查通知书的，被检查人有权拒绝检查；两项均已出示时本条拒绝权不成立。"
     scopeNote := "只核验两项证件是否均已出示；证件真伪及出示方式留作外部事实。"
     externalFacts := ["税务检查证是否已出示；税务检查通知书是否已出示。"] },
   fun certificateShown noticeShown =>
     if certificateShown && noticeShown then .negated else .established⟩

@[legal_model] def inspectionConfidentialityBreach : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art59p1
     methods := [.literal]
     conclusion := "税务机关派出人员进行税务检查时有责任为被检查人保守秘密；违反保密责任披露相关信息的，落入本条保密义务的违反对应状态。"
     scopeNote := "只核验是否存在违反检查保密责任的具体披露行为；秘密范围和责任形式留作外部事实。"
     externalFacts := ["检查人员是否违反保密责任披露被检查人信息。"] },
   fun unlawfulDisclosure => if unlawfulDisclosure then .established else .negated⟩

theorem refusal_right_when_both_credentials_missing :
    refusalRightOnCredentialsMissing.expected false false = .established := rfl
theorem refusal_right_when_certificate_missing :
    refusalRightOnCredentialsMissing.expected false true = .established := rfl
theorem refusal_right_when_notice_missing :
    refusalRightOnCredentialsMissing.expected true false = .established := rfl
theorem no_refusal_right_when_both_shown :
    refusalRightOnCredentialsMissing.expected true true = .negated := rfl
theorem confidentiality_breach_established : inspectionConfidentialityBreach.expected true = .established := rfl
theorem no_confidentiality_breach_without_disclosure : inspectionConfidentialityBreach.expected false = .negated := rfl

/-! ## 第60条：税务登记、账簿凭证、税控装置及税务登记证件罚则 -/

@[legal_source] def art60p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "1"⟩
  quotation := "纳税人有下列行为之一的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，处二千元以上一万元以下的罚款：\n（一）未按照规定的期限申报办理税务登记、变更或者注销登记的；\n（二）未按照规定设置、保管帐簿或者保管记帐凭证和有关资料的；\n（三）未按照规定将财务、会计制度或者财务、会计处理办法和会计核算软件报送税务机关备查的；\n（四）未按照规定将其全部银行帐号向税务机关报告的；\n（五）未按照规定安装、使用税控装置，或者损毁或者擅自改动税控装置的。"

@[legal_source] def art60p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "2"⟩
  quotation := "纳税人不办理税务登记的，由税务机关责令限期改正；逾期不改正的，经税务机关提请，由工商行政管理机关吊销其营业执照。"

@[legal_source] def art60p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "3"⟩
  quotation := "纳税人未按照规定使用税务登记证件，或者转借、涂改、损毁、买卖、伪造税务登记证件的，处二千元以上一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款。"

@[legal_auxiliary "用于接收第60条第1款五项法定违法行为的输入，不自动认定其法律含义"]
structure RegistrationViolationFacts where
  lateRegistrationChangeCancellation : Bool
  improperBooksOrVouchers : Bool
  failureToReportAccountingSystem : Bool
  failureToReportBankAccounts : Bool
  taxControlDeviceViolation : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "第60条第1款五项违法行为的析取汇总"]
def hasRegistrationViolation (f : RegistrationViolationFacts) : Bool :=
  f.lateRegistrationChangeCancellation || f.improperBooksOrVouchers ||
    f.failureToReportAccountingSystem || f.failureToReportBankAccounts ||
    f.taxControlDeviceViolation

@[legal_model] def registrationViolationEstablished : LegalModel (RegistrationViolationFacts → FactStatus) :=
  ⟨{ source := art60p1
     methods := [.literal]
     conclusion := "纳税人存在第60条第1款第一至五项所列行为之一的，触发责令限期改正及相应罚款规定。"
     scopeNote := "只核验五项行为是否至少有一项成立；各项行为的具体事实和情节严重程度留作外部事实。"
     externalFacts := ["纳税人是否存在第60条第1款五项所列行为之一。"] },
   fun f => if hasRegistrationViolation f then .established else .negated⟩

@[legal_model] def registrationViolationFineBand : LegalModel (Bool → Nat → FactStatus) :=
  ⟨{ source := art60p1
     methods := [.literal]
     conclusion := "存在第60条第1款所列行为的，一般可以处二千元以下罚款；情节严重的，处二千元以上一万元以下罚款。金额以分计并含本数。"
     scopeNote := "只核验已认定违法行为后的罚款金额是否落入相应幅度；一般档未设正数下界，拟罚金额为 0 时返回未定；是否实际罚款和情节严重程度留作外部事实。"
     externalFacts := ["情节是否严重；拟处罚款金额（单位：分）。"] },
   fun serious fine =>
     if serious then
       if 200_000 ≤ fine ∧ fine ≤ 1_000_000 then .established else .negated
     else if fine = 0 then .undetermined
     else if fine ≤ 200_000 then .established else .negated⟩

@[legal_model] def licenseRevocationCondition : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art60p2
     methods := [.literal]
     conclusion := "纳税人拒不办理税务登记，经责令限期改正而逾期不改正的，税务机关可以提请工商行政管理机关吊销其营业执照。"
     scopeNote := "只核验不办理税务登记和逾期不改正两个条件；工商行政管理机关是否实际吊销留作外部事实。"
     externalFacts := ["纳税人是否不办理税务登记；是否经责令限期改正而逾期不改正。"] },
   fun refusesRegistration stillFailsAfterOrder =>
     if refusesRegistration && stillFailsAfterOrder then .established else .negated⟩

@[legal_model] def registrationCertificateFineBand : LegalModel (Bool → Nat → FactStatus) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "未按规定使用税务登记证件，或者转借、涂改、损毁、买卖、伪造税务登记证件的，处二千元以上一万元以下罚款；情节严重的，处一万元以上五万元以下罚款。金额以分计并含本数。"
     scopeNote := "只核验已认定第3款违法行为后的罚款金额是否落入相应幅度；是否实际处罚和情节严重程度留作外部事实。"
     externalFacts := ["是否存在第3款所列税务登记证件违法行为；情节是否严重；拟处罚款金额（单位：分）。"] },
   fun serious fine =>
     if serious then
       if 1_000_000 ≤ fine ∧ fine ≤ 5_000_000 then .established else .negated
     else
       if 200_000 ≤ fine ∧ fine ≤ 1_000_000 then .established else .negated⟩

theorem registration_violation_item1 : registrationViolationEstablished.expected ⟨true, false, false, false, false⟩ = .established := rfl
theorem registration_violation_item2 : registrationViolationEstablished.expected ⟨false, true, false, false, false⟩ = .established := rfl
theorem registration_violation_item3 : registrationViolationEstablished.expected ⟨false, false, true, false, false⟩ = .established := rfl
theorem registration_violation_item4 : registrationViolationEstablished.expected ⟨false, false, false, true, false⟩ = .established := rfl
theorem registration_violation_item5 : registrationViolationEstablished.expected ⟨false, false, false, false, true⟩ = .established := rfl
theorem no_registration_violation_all_false : registrationViolationEstablished.expected ⟨false, false, false, false, false⟩ = .negated := rfl
theorem all_registration_violations_established : registrationViolationEstablished.expected ⟨true, true, true, true, true⟩ = .established := rfl
theorem registration_fine_ordinary_upper_edge : registrationViolationFineBand.expected false 200_000 = .established := rfl
theorem registration_fine_ordinary_above_edge : registrationViolationFineBand.expected false 200_001 = .negated := rfl
theorem registration_fine_serious_lower_edge : registrationViolationFineBand.expected true 200_000 = .established := rfl
theorem registration_fine_serious_below_edge : registrationViolationFineBand.expected true 199_999 = .negated := rfl
theorem registration_fine_serious_upper_edge : registrationViolationFineBand.expected true 1_000_000 = .established := rfl
theorem registration_fine_serious_above_edge : registrationViolationFineBand.expected true 1_000_001 = .negated := rfl
theorem license_revocation_condition_triggered :
    licenseRevocationCondition.expected true true = .established := rfl
theorem no_license_revocation_without_registration_refusal :
    licenseRevocationCondition.expected false true = .negated := rfl
theorem no_license_revocation_without_continued_failure :
    licenseRevocationCondition.expected true false = .negated := rfl
theorem certificate_fine_ordinary_lower_edge : registrationCertificateFineBand.expected false 200_000 = .established := rfl
theorem certificate_fine_ordinary_below_edge : registrationCertificateFineBand.expected false 199_999 = .negated := rfl
theorem certificate_fine_ordinary_upper_edge : registrationCertificateFineBand.expected false 1_000_000 = .established := rfl
theorem certificate_fine_ordinary_above_edge : registrationCertificateFineBand.expected false 1_000_001 = .negated := rfl
theorem certificate_fine_serious_lower_edge : registrationCertificateFineBand.expected true 1_000_000 = .established := rfl
theorem certificate_fine_serious_below_edge : registrationCertificateFineBand.expected true 999_999 = .negated := rfl
theorem certificate_fine_serious_upper_edge : registrationCertificateFineBand.expected true 5_000_000 = .established := rfl
theorem certificate_fine_serious_above_edge : registrationCertificateFineBand.expected true 5_000_001 = .negated := rfl

/-! ## 第62条：逾期申报、报送资料罚则 -/

@[legal_source] def art62p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 62, "1"⟩
  quotation := "纳税人未按照规定的期限办理纳税申报和报送纳税资料的，或者扣缴义务人未按照规定的期限向税务机关报送代扣代缴、代收代缴税款报告表和有关资料的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，可以处二千元以上一万元以下的罚款。"

@[legal_model] def lateFilingEstablished : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art62p1
     methods := [.literal]
     conclusion := "纳税人逾期办理纳税申报并报送纳税资料，或者扣缴义务人逾期报送代扣代缴、代收代缴税款报告表和有关资料的，触发责令限期改正及罚款规定。"
     scopeNote := "只核验两类主体之一是否存在逾期申报或者逾期报送行为；申报资料具体内容留作外部事实。"
     externalFacts := ["纳税人是否逾期办理纳税申报并报送资料；扣缴义务人是否逾期报送报告表和有关资料。"] },
   fun taxpayerLate withholderLate =>
     if taxpayerLate || withholderLate then .established else .negated⟩

@[legal_model] def lateFilingFineBand : LegalModel (Bool → Nat → FactStatus) :=
  ⟨{ source := art62p1
     methods := [.literal]
     conclusion := "逾期申报或者报送资料的，一般可以处二千元以下罚款；情节严重的，可以处二千元以上一万元以下罚款。金额以分计并含本数。"
     scopeNote := "只核验已认定逾期申报行为后的罚款金额是否落入相应幅度；一般档未设正数下界，拟罚金额为 0 时返回未定；是否实际罚款和情节严重程度留作外部事实。"
     externalFacts := ["情节是否严重；拟处罚款金额（单位：分）。"] },
   fun serious fine =>
     if serious then
       if 200_000 ≤ fine ∧ fine ≤ 1_000_000 then .established else .negated
     else if fine = 0 then .undetermined
     else if fine ≤ 200_000 then .established else .negated⟩

theorem late_filing_taxpayer_triggered : lateFilingEstablished.expected true false = .established := rfl
theorem late_filing_withholder_triggered : lateFilingEstablished.expected false true = .established := rfl
theorem no_late_filing_triggered : lateFilingEstablished.expected false false = .negated := rfl
theorem both_late_filing_triggered : lateFilingEstablished.expected true true = .established := rfl
theorem late_filing_fine_ordinary_upper : lateFilingFineBand.expected false 200_000 = .established := rfl
theorem late_filing_fine_ordinary_above : lateFilingFineBand.expected false 200_001 = .negated := rfl
theorem late_filing_fine_serious_lower : lateFilingFineBand.expected true 200_000 = .established := rfl
theorem late_filing_fine_serious_below : lateFilingFineBand.expected true 199_999 = .negated := rfl
theorem late_filing_fine_serious_upper : lateFilingFineBand.expected true 1_000_000 = .established := rfl
theorem late_filing_fine_serious_above : lateFilingFineBand.expected true 1_000_001 = .negated := rfl

/-! ## 第63条：偷税认定、追缴与罚款幅度 -/

@[legal_source] def art63p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 63, "1"⟩
  quotation := "纳税人伪造、变造、隐匿、擅自销毁帐簿、记帐凭证，或者在帐簿上多列支出或者不列、少列收入，或者经税务机关通知申报而拒不申报或者进行虚假的纳税申报，不缴或者少缴应纳税款的，是偷税。对纳税人偷税的，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。"

@[legal_source] def art63p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 63, "2"⟩
  quotation := "扣缴义务人采取前款所列手段，不缴或者少缴已扣、已收税款，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。"

@[legal_auxiliary "用于接收第63条列举的偷税手段与不缴少缴结果的输入，不自动认定其法律含义"]
structure TaxEvasionFacts where
  forgedAlteredConcealedDestroyedBooks : Bool
  inflatedExpenseOrUnderstatedIncome : Bool
  refusedOrFalseDeclarationAfterNotice : Bool
  underpaidTax : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "第63条第1款所列偷税手段的析取汇总"]
def hasEvasionMeans (f : TaxEvasionFacts) : Bool :=
  f.forgedAlteredConcealedDestroyedBooks || f.inflatedExpenseOrUnderstatedIncome ||
    f.refusedOrFalseDeclarationAfterNotice

@[legal_model] def taxEvasionEstablished : LegalModel (TaxEvasionFacts → FactStatus) :=
  ⟨{ source := art63p1
     methods := [.literal]
     conclusion := "纳税人采取第63条第1款所列伪造变造隐匿销毁帐簿凭证、多列支出少列收入或者拒不申报虚假申报手段，不缴或者少缴应纳税款的，构成偷税。"
     scopeNote := "只核验三类手段之一与不缴少缴应纳税款结果是否同时成立；主观故意和具体数额认定留作外部事实。"
     externalFacts := ["是否实施第63条第1款所列任一手段；是否因此不缴或者少缴应纳税款。"] },
   fun f => if hasEvasionMeans f && f.underpaidTax then .established else .negated⟩

@[legal_model] def taxEvasionFineBand : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art63p1
     methods := [.literal]
     supporting := [⟨art63p2, .relatedProvision, "第2款规定扣缴义务人采取前款所列手段不缴少缴已扣已收税款，适用相同的追缴和罚款幅度"⟩]
     conclusion := "偷税的，由税务机关追缴不缴或者少缴的税款、滞纳金，并处不缴或者少缴税款百分之五十以上五倍以下罚款；金额以分计，以整数不等式精确表达比例边界。"
     scopeNote := "只核验罚款金额是否落在不缴少缴税款的百分之五十至五倍闭区间；基数须为正值，基数为 0 时比例带无意义并返回未定；追缴执行、滞纳金计算和刑事责任留作外部事实。"
     externalFacts := ["不缴或者少缴税款基数（单位：分）；拟处罚款金额（单位：分）。"] },
   fun base fine =>
     if base = 0 then .undetermined
     else if base ≤ 2 * fine && fine ≤ 5 * base then .established else .negated⟩

@[legal_model] def withholderTaxEvasionEstablished : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art63p2
     methods := [.literal]
     conclusion := "扣缴义务人采取第63条第1款所列手段，不缴或者少缴已扣、已收税款的，适用第63条追缴和处罚规定。"
     scopeNote := "只核验扣缴义务人是否采取前款手段且不缴少缴已扣已收税款；税款扣收事实和数额留作外部事实。"
     externalFacts := ["扣缴义务人是否采取前款所列手段；是否不缴或者少缴已扣、已收税款。"] },
   fun usesListedMeans underpaysWithheld =>
     if usesListedMeans && underpaysWithheld then .established else .negated⟩

theorem evasion_books_means_with_underpayment :
    taxEvasionEstablished.expected ⟨true, false, false, true⟩ = .established := rfl
theorem evasion_expense_means_with_underpayment :
    taxEvasionEstablished.expected ⟨false, true, false, true⟩ = .established := rfl
theorem evasion_declaration_means_with_underpayment :
    taxEvasionEstablished.expected ⟨false, false, true, true⟩ = .established := rfl
theorem evasion_means_without_underpayment_denied :
    taxEvasionEstablished.expected ⟨true, true, true, false⟩ = .negated := rfl
theorem evasion_underpayment_without_means_denied :
    taxEvasionEstablished.expected ⟨false, false, false, true⟩ = .negated := rfl
theorem evasion_all_elements_established :
    taxEvasionEstablished.expected ⟨true, true, true, true⟩ = .established := rfl
theorem evasion_fine_lower_edge : taxEvasionFineBand.expected 1_000 500 = .established := rfl
theorem evasion_fine_below_lower_edge : taxEvasionFineBand.expected 1_000 499 = .negated := rfl
theorem evasion_fine_upper_edge : taxEvasionFineBand.expected 1_000 5_000 = .established := rfl
theorem evasion_fine_above_upper_edge : taxEvasionFineBand.expected 1_000 5_001 = .negated := rfl
theorem evasion_fine_zero_base : taxEvasionFineBand.expected 0 0 = .undetermined := rfl
theorem withholder_evasion_triggered : withholderTaxEvasionEstablished.expected true true = .established := rfl
theorem withholder_evasion_denied_without_means : withholderTaxEvasionEstablished.expected false true = .negated := rfl
theorem withholder_evasion_denied_without_underpayment : withholderTaxEvasionEstablished.expected true false = .negated := rfl

/-! ## 第64条：虚假计税依据与不申报不缴少缴税款 -/

@[legal_source] def art64p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 64, "1"⟩
  quotation := "纳税人、扣缴义务人编造虚假计税依据的，由税务机关责令限期改正，并处五万元以下的罚款。"

@[legal_source] def art64p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 64, "2"⟩
  quotation := "纳税人不进行纳税申报，不缴或者少缴应纳税款的，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款。"

@[legal_model] def falseTaxBasisFine : LegalModel (Bool → Nat → FactStatus) :=
  ⟨{ source := art64p1
     methods := [.literal]
     conclusion := "纳税人、扣缴义务人编造虚假计税依据的，由税务机关责令限期改正，并处五万元以下罚款。金额以分计并含本数。"
     scopeNote := "只核验虚假计税依据是否存在以及罚款是否不超过五万元；拟罚金额为 0 时返回未定（罚款须为正数且本条未设下界）；虚假依据具体内容留作外部事实。"
     externalFacts := ["是否编造虚假计税依据；拟处罚款金额（单位：分）。"] },
   fun falseBasis fine =>
     if falseBasis then
       if fine = 0 then .undetermined
       else if fine ≤ 5_000_000 then .established else .negated
     else .negated⟩

@[legal_model] def nonFilingUnderpaymentLiability : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art64p2
     methods := [.literal]
     conclusion := "纳税人不进行纳税申报，不缴或者少缴应纳税款的，由税务机关追缴税款、滞纳金并处罚款。"
     scopeNote := "只核验不进行纳税申报与不缴少缴应纳税款两个条件；具体申报义务和税款数额留作外部事实。"
     externalFacts := ["纳税人是否不进行纳税申报；是否不缴或者少缴应纳税款。"] },
   fun noFiling underpaid =>
     if noFiling && underpaid then .established else .negated⟩

@[legal_model] def nonFilingPenaltyBand : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art64p2
     methods := [.literal]
     conclusion := "不进行纳税申报而不缴或者少缴应纳税款的，并处不缴或者少缴税款百分之五十以上五倍以下罚款；金额以分计，以整数不等式精确表达比例边界。"
     scopeNote := "只核验罚款金额是否落在不缴少缴税款的百分之五十至五倍闭区间；基数须为正值，基数为 0 时比例带无意义并返回未定；追缴和滞纳金执行留作外部事实。"
     externalFacts := ["不缴或者少缴税款基数（单位：分）；拟处罚款金额（单位：分）。"] },
   fun base fine =>
     if base = 0 then .undetermined
     else if base ≤ 2 * fine && fine ≤ 5 * base then .established else .negated⟩

theorem false_basis_fine_below_limit : falseTaxBasisFine.expected true 5_000_000 = .established := rfl
theorem false_basis_fine_above_limit : falseTaxBasisFine.expected true 5_000_001 = .negated := rfl
theorem false_basis_fine_zero : falseTaxBasisFine.expected true 0 = .undetermined := rfl
theorem no_false_basis_no_fine : falseTaxBasisFine.expected false 0 = .negated := rfl
theorem non_filing_underpayment_triggered : nonFilingUnderpaymentLiability.expected true true = .established := rfl
theorem non_filing_without_underpayment_denied : nonFilingUnderpaymentLiability.expected true false = .negated := rfl
theorem underpayment_without_non_filing_denied : nonFilingUnderpaymentLiability.expected false true = .negated := rfl
theorem non_filing_fine_lower_edge : nonFilingPenaltyBand.expected 1_000 500 = .established := rfl
theorem non_filing_fine_below_lower_edge : nonFilingPenaltyBand.expected 1_000 499 = .negated := rfl
theorem non_filing_fine_upper_edge : nonFilingPenaltyBand.expected 1_000 5_000 = .established := rfl
theorem non_filing_fine_above_upper_edge : nonFilingPenaltyBand.expected 1_000 5_001 = .negated := rfl

/-! ## 第65条：转移隐匿财产妨碍追缴欠税的罚则 -/

@[legal_source] def art65p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 65, "1"⟩
  quotation := "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，妨碍税务机关追缴欠缴的税款的，由税务机关追缴欠缴的税款、滞纳金，并处欠缴税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。"

@[legal_model] def hinderRecoveryEstablished : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art65p1
     methods := [.literal]
     conclusion := "纳税人欠缴应纳税款，采取转移或者隐匿财产手段妨碍税务机关追缴欠缴税款的，触发追缴、滞纳金和罚款规定。"
     scopeNote := "只核验欠缴税款与转移隐匿财产妨碍追缴两个条件；妨碍程度和具体财产去向留作外部事实。"
     externalFacts := ["纳税人是否欠缴应纳税款；是否采取转移或者隐匿财产手段妨碍税务机关追缴。"] },
   fun hasArrears transfersToHinder =>
     if hasArrears && transfersToHinder then .established else .negated⟩

@[legal_model] def hinderRecoveryFineBand : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art65p1
     methods := [.literal]
     conclusion := "妨碍追缴欠缴税款的，并处欠缴税款百分之五十以上五倍以下罚款；金额以分计，以整数不等式精确表达比例边界。"
     scopeNote := "只核验罚款金额是否落在欠缴税款的百分之五十至五倍闭区间；基数须为正值，基数为 0 时比例带无意义并返回未定；追缴和刑事责任留作外部事实。"
     externalFacts := ["欠缴税款基数（单位：分）；拟处罚款金额（单位：分）。"] },
   fun base fine =>
     if base = 0 then .undetermined
     else if base ≤ 2 * fine && fine ≤ 5 * base then .established else .negated⟩

theorem hinder_recovery_triggered : hinderRecoveryEstablished.expected true true = .established := rfl
theorem no_arrears_no_hinder_recovery : hinderRecoveryEstablished.expected false true = .negated := rfl
theorem no_transfer_no_hinder_recovery : hinderRecoveryEstablished.expected true false = .negated := rfl
theorem hinder_fine_lower_edge : hinderRecoveryFineBand.expected 1_000 500 = .established := rfl
theorem hinder_fine_below_lower_edge : hinderRecoveryFineBand.expected 1_000 499 = .negated := rfl
theorem hinder_fine_upper_edge : hinderRecoveryFineBand.expected 1_000 5_000 = .established := rfl
theorem hinder_fine_above_upper_edge : hinderRecoveryFineBand.expected 1_000 5_001 = .negated := rfl

/-! ## 第66条：骗取出口退税的追缴、罚款与停止办理出口退税 -/

@[legal_source] def art66p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 66, "1"⟩
  quotation := "以假报出口或者其他欺骗手段，骗取国家出口退税款的，由税务机关追缴其骗取的退税款，并处骗取税款一倍以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。"

@[legal_source] def art66p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 66, "2"⟩
  quotation := "对骗取国家出口退税款的，税务机关可以在规定期间内停止为其办理出口退税。"

@[legal_model] def exportRefundFraudEstablished : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art66p1
     methods := [.literal]
     conclusion := "以假报出口或者其他欺骗手段骗取国家出口退税款的，触发追缴退税款及罚款规定。"
     scopeNote := "只核验欺骗手段与骗取出口退税款两个条件；手段具体形态和骗取数额留作外部事实。"
     externalFacts := ["是否采用假报出口或者其他欺骗手段；是否骗取国家出口退税款。"] },
   fun deceptiveMeans obtainedRefund =>
     if deceptiveMeans && obtainedRefund then .established else .negated⟩

@[legal_model] def exportRefundFraudFineBand : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art66p1
     methods := [.literal]
     conclusion := "骗取出口退税款的，并处骗取税款一倍以上五倍以下罚款；金额以分计并含本数。"
     scopeNote := "只核验罚款金额是否落在骗取税款的一倍至五倍闭区间；基数须为正值，基数为 0 时比例带无意义并返回未定；追缴和刑事责任留作外部事实。"
     externalFacts := ["骗取税款基数（单位：分）；拟处罚款金额（单位：分）。"] },
   fun base fine =>
     if base = 0 then .undetermined
     else if base ≤ fine && fine ≤ 5 * base then .established else .negated⟩

@[legal_model] def exportRefundSuspensionAllowed : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art66p2
     methods := [.literal]
     conclusion := "对骗取国家出口退税款的，税务机关可以在规定期间内停止为其办理出口退税。"
     scopeNote := "只核验骗取出口退税事实与规定期间两个条件；是否实际停止办理及期间长短留作外部事实。"
     externalFacts := ["是否存在骗取国家出口退税款事实；是否处于规定期间内。"] },
   fun fraudEstablished withinSpecifiedPeriod =>
     if fraudEstablished && withinSpecifiedPeriod then .established else .negated⟩

theorem export_refund_fraud_triggered : exportRefundFraudEstablished.expected true true = .established := rfl
theorem export_refund_fraud_denied_no_deception : exportRefundFraudEstablished.expected false true = .negated := rfl
theorem export_refund_fraud_denied_no_refund : exportRefundFraudEstablished.expected true false = .negated := rfl
theorem export_refund_fine_lower_edge : exportRefundFraudFineBand.expected 100 100 = .established := rfl
theorem export_refund_fine_below_lower_edge : exportRefundFraudFineBand.expected 100 99 = .negated := rfl
theorem export_refund_fine_upper_edge : exportRefundFraudFineBand.expected 100 500 = .established := rfl
theorem export_refund_fine_above_upper_edge : exportRefundFraudFineBand.expected 100 501 = .negated := rfl
theorem export_refund_suspension_allowed : exportRefundSuspensionAllowed.expected true true = .established := rfl
theorem export_refund_suspension_denied_no_fraud : exportRefundSuspensionAllowed.expected false true = .negated := rfl
theorem export_refund_suspension_denied_outside_period : exportRefundSuspensionAllowed.expected true false = .negated := rfl

/-! ## 第67条：抗税认定与情节轻微未构成犯罪的罚款 -/

@[legal_source] def art67p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 67, "1"⟩
  quotation := "以暴力、威胁方法拒不缴纳税款的，是抗税，除由税务机关追缴其拒缴的税款、滞纳金外，依法追究刑事责任。情节轻微，未构成犯罪的，由税务机关追缴其拒缴的税款、滞纳金，并处拒缴税款一倍以上五倍以下的罚款。"

@[legal_model] def taxResistanceEstablished : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "以暴力、威胁方法拒不缴纳税款的，构成抗税。"
     scopeNote := "只核验暴力威胁方法与拒不缴纳税款两个条件；行为程度和刑事责任认定留作外部事实。"
     externalFacts := ["是否采用暴力、威胁方法；是否拒不缴纳税款。"] },
   fun violenceOrThreat refusesTax =>
     if violenceOrThreat && refusesTax then .established else .negated⟩

@[legal_model] def minorTaxResistanceFineBand : LegalModel (Bool → Nat → Nat → FactStatus) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "抗税情节轻微、未构成犯罪的，由税务机关追缴税款、滞纳金，并处拒缴税款一倍以上五倍以下罚款；金额以分计并含本数。"
     scopeNote := "只核验情节轻微未构成犯罪前提下的罚款幅度；基数须为正值，基数为 0 时比例带无意义并返回未定；情节判断、是否构成犯罪和追缴执行留作外部事实。"
     externalFacts := ["抗税是否情节轻微且未构成犯罪；拒缴税款基数（单位：分）；拟处罚款金额（单位：分）。"] },
   fun minorNoCrime base fine =>
     if minorNoCrime then
       if base = 0 then .undetermined
       else if base ≤ fine && fine ≤ 5 * base then .established else .negated
     else .negated⟩

theorem tax_resistance_triggered : taxResistanceEstablished.expected true true = .established := rfl
theorem tax_resistance_denied_no_violence : taxResistanceEstablished.expected false true = .negated := rfl
theorem tax_resistance_denied_no_refusal : taxResistanceEstablished.expected true false = .negated := rfl
theorem minor_resistance_fine_lower_edge : minorTaxResistanceFineBand.expected true 100 100 = .established := rfl
theorem minor_resistance_fine_below_lower_edge : minorTaxResistanceFineBand.expected true 100 99 = .negated := rfl
theorem minor_resistance_fine_upper_edge : minorTaxResistanceFineBand.expected true 100 500 = .established := rfl
theorem minor_resistance_fine_above_upper_edge : minorTaxResistanceFineBand.expected true 100 501 = .negated := rfl
theorem minor_resistance_fine_denied_not_minor : minorTaxResistanceFineBand.expected false 100 100 = .negated := rfl

/-! ## 第68条：责令限期缴纳逾期仍不缴的强制执行与罚款 -/

@[legal_source] def art68p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 68, "1"⟩
  quotation := "纳税人、扣缴义务人在规定期限内不缴或者少缴应纳或者应解缴的税款，经税务机关责令限期缴纳，逾期仍未缴纳的，税务机关除依照本法第四十条的规定采取强制执行措施追缴其不缴或者少缴的税款外，可以处不缴或者少缴的税款百分之五十以上五倍以下的罚款。"

@[legal_model] def overdueAfterOrderLiability : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art68p1
     methods := [.literal]
     conclusion := "纳税人、扣缴义务人在规定期限内不缴或者少缴应纳或者应解缴税款，经责令限期缴纳逾期仍未缴纳的，税务机关可以采取强制执行措施并处罚款。"
     scopeNote := "只核验原期限未缴解与责令后逾期仍未缴纳两个条件；强制执行具体措施依第40条另行核验。"
     externalFacts := ["是否在规定期限内不缴或者少缴应纳、应解缴税款；经责令限期缴纳后是否逾期仍未缴纳。"] },
   fun failedOriginalPeriod stillUnpaidAfterOrder =>
     if failedOriginalPeriod && stillUnpaidAfterOrder then .established else .negated⟩

@[legal_model] def overdueAfterOrderFineBand : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art68p1
     methods := [.literal]
     conclusion := "责令限期缴纳逾期仍未缴纳的，可以处不缴或者少缴税款百分之五十以上五倍以下罚款；金额以分计，以整数不等式精确表达比例边界。"
     scopeNote := "只核验罚款金额是否落在不缴少缴税款的百分之五十至五倍闭区间；基数须为正值，基数为 0 时比例带无意义并返回未定；强制执行和是否实际罚款留作外部事实。"
     externalFacts := ["不缴或者少缴税款基数（单位：分）；拟处罚款金额（单位：分）。"] },
   fun base fine =>
     if base = 0 then .undetermined
     else if base ≤ 2 * fine && fine ≤ 5 * base then .established else .negated⟩

theorem overdue_after_order_triggered : overdueAfterOrderLiability.expected true true = .established := rfl
theorem overdue_after_order_denied_original_paid : overdueAfterOrderLiability.expected false true = .negated := rfl
theorem overdue_after_order_denied_after_order_paid : overdueAfterOrderLiability.expected true false = .negated := rfl
theorem overdue_fine_lower_edge : overdueAfterOrderFineBand.expected 1_000 500 = .established := rfl
theorem overdue_fine_below_lower_edge : overdueAfterOrderFineBand.expected 1_000 499 = .negated := rfl
theorem overdue_fine_upper_edge : overdueAfterOrderFineBand.expected 1_000 5_000 = .established := rfl
theorem overdue_fine_above_upper_edge : overdueAfterOrderFineBand.expected 1_000 5_001 = .negated := rfl

/-! ## 第70条：逃避、拒绝或者阻挠税务检查的罚则 -/

@[legal_source] def art70p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 70, "1"⟩
  quotation := "纳税人、扣缴义务人逃避、拒绝或者以其他方式阻挠税务机关检查的，由税务机关责令改正，可以处一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款。"

@[legal_model] def inspectionObstructionEstablished : LegalModel (Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art70p1
     methods := [.literal]
     conclusion := "纳税人、扣缴义务人逃避、拒绝或者以其他方式阻挠税务机关检查的，触发责令改正及罚款规定。"
     scopeNote := "只核验三类阻挠方式是否至少有一类成立；行为主体资格和具体情节留作外部事实。"
     externalFacts := ["是否逃避税务检查；是否拒绝税务检查；是否以其他方式阻挠税务检查。"] },
   fun evades refuses otherwiseObstructs =>
     if evades || refuses || otherwiseObstructs then .established else .negated⟩

@[legal_model] def inspectionObstructionFineBand : LegalModel (Bool → Nat → FactStatus) :=
  ⟨{ source := art70p1
     methods := [.literal]
     conclusion := "阻挠税务检查的，一般可以处一万元以下罚款；情节严重的，处一万元以上五万元以下罚款。金额以分计并含本数。"
     scopeNote := "只核验已认定阻挠检查行为后的罚款金额是否落入相应幅度；一般档未设正数下界，拟罚金额为 0 时返回未定；是否实际罚款和情节严重程度留作外部事实。"
     externalFacts := ["情节是否严重；拟处罚款金额（单位：分）。"] },
   fun serious fine =>
     if serious then
       if 1_000_000 ≤ fine ∧ fine ≤ 5_000_000 then .established else .negated
     else if fine = 0 then .undetermined
     else if fine ≤ 1_000_000 then .established else .negated⟩

theorem obstruction_evasion_triggered : inspectionObstructionEstablished.expected true false false = .established := rfl
theorem obstruction_refusal_triggered : inspectionObstructionEstablished.expected false true false = .established := rfl
theorem obstruction_other_triggered : inspectionObstructionEstablished.expected false false true = .established := rfl
theorem no_obstruction_denied : inspectionObstructionEstablished.expected false false false = .negated := rfl
theorem obstruction_ordinary_upper_edge : inspectionObstructionFineBand.expected false 1_000_000 = .established := rfl
theorem obstruction_ordinary_above_edge : inspectionObstructionFineBand.expected false 1_000_001 = .negated := rfl
theorem obstruction_serious_lower_edge : inspectionObstructionFineBand.expected true 1_000_000 = .established := rfl
theorem obstruction_serious_below_edge : inspectionObstructionFineBand.expected true 999_999 = .negated := rfl
theorem obstruction_serious_upper_edge : inspectionObstructionFineBand.expected true 5_000_000 = .established := rfl
theorem obstruction_serious_above_edge : inspectionObstructionFineBand.expected true 5_000_001 = .negated := rfl

/-! ## 第73条：金融机构拒绝检查、冻结扣缴或者帮助转移存款的罚则 -/

@[legal_source] def art73p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 73, "1"⟩
  quotation := "纳税人、扣缴义务人的开户银行或者其他金融机构拒绝接受税务机关依法检查纳税人、扣缴义务人存款帐户，或者拒绝执行税务机关作出的冻结存款或者扣缴税款的决定，或者在接到税务机关的书面通知后帮助纳税人、扣缴义务人转移存款，造成税款流失的，由税务机关处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一千元以上一万元以下的罚款。"

@[legal_auxiliary "用于接收第73条所列金融机构三类行为与税款流失结果的输入，不自动认定其法律含义"]
structure FinancialObstructionFacts where
  refusesDepositAccountInspection : Bool
  refusesFreezeOrDeduction : Bool
  helpsTransferAfterWrittenNotice : Bool
  causesTaxLoss : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "第73条所列金融机构三类行为的析取汇总"]
def hasFinancialObstruction (f : FinancialObstructionFacts) : Bool :=
  f.refusesDepositAccountInspection || f.refusesFreezeOrDeduction || f.helpsTransferAfterWrittenNotice

@[legal_model] def financialInstitutionViolation : LegalModel (FinancialObstructionFacts → FactStatus) :=
  ⟨{ source := art73p1
     methods := [.literal]
     conclusion := "开户银行或者其他金融机构拒绝接受依法检查存款帐户、拒绝执行冻结存款或者扣缴税款决定，或者在收到书面通知后帮助转移存款，造成税款流失的，触发对机构和责任人员罚款规定。"
     scopeNote := "只核验三类行为之一与造成税款流失结果是否同时成立；主体范围、直接责任人员身份和流失数额留作外部事实。"
     externalFacts := ["金融机构是否实施三类行为之一；是否造成税款流失。"] },
   fun f => if hasFinancialObstruction f && f.causesTaxLoss then .established else .negated⟩

@[legal_model] def financialInstitutionFineBand : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art73p1
     methods := [.literal]
     conclusion := "造成税款流失的，对金融机构处十万元以上五十万元以下罚款。金额以分计并含本数。"
     scopeNote := "只核验对金融机构罚款金额是否落在十万元至五十万元闭区间；是否实际处罚留作外部事实。"
     externalFacts := ["拟对金融机构处罚款金额（单位：分）。"] },
   fun fine => if 10_000_000 ≤ fine ∧ fine ≤ 50_000_000 then .established else .negated⟩

@[legal_model] def financialInstitutionResponsiblePersonFineBand : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art73p1
     methods := [.literal]
     conclusion := "造成税款流失的，对直接负责的主管人员和其他直接责任人员处一千元以上一万元以下罚款。金额以分计并含本数。"
     scopeNote := "只核验对直接责任人员罚款金额是否落在一千元至一万元闭区间；责任人员身份和实际处罚留作外部事实。"
     externalFacts := ["拟对直接负责的主管人员或者其他直接责任人员处罚款金额（单位：分）。"] },
   fun fine => if 100_000 ≤ fine ∧ fine ≤ 1_000_000 then .established else .negated⟩

theorem financial_institution_refuses_inspection_with_loss :
    financialInstitutionViolation.expected ⟨true, false, false, true⟩ = .established := rfl
theorem financial_institution_refuses_freeze_with_loss :
    financialInstitutionViolation.expected ⟨false, true, false, true⟩ = .established := rfl
theorem financial_institution_helps_transfer_with_loss :
    financialInstitutionViolation.expected ⟨false, false, true, true⟩ = .established := rfl
theorem financial_institution_no_loss_denied :
    financialInstitutionViolation.expected ⟨true, true, true, false⟩ = .negated := rfl
theorem financial_institution_no_obstruction_denied :
    financialInstitutionViolation.expected ⟨false, false, false, true⟩ = .negated := rfl
theorem institutional_fine_below_edge : financialInstitutionFineBand.expected 9_999_999 = .negated := rfl
theorem institutional_fine_lower_edge : financialInstitutionFineBand.expected 10_000_000 = .established := rfl
theorem institutional_fine_upper_edge : financialInstitutionFineBand.expected 50_000_000 = .established := rfl
theorem institutional_fine_above_edge : financialInstitutionFineBand.expected 50_000_001 = .negated := rfl
theorem responsible_person_fine_below_edge :
    financialInstitutionResponsiblePersonFineBand.expected 99_999 = .negated := rfl
theorem responsible_person_fine_lower_edge :
    financialInstitutionResponsiblePersonFineBand.expected 100_000 = .established := rfl
theorem responsible_person_fine_upper_edge :
    financialInstitutionResponsiblePersonFineBand.expected 1_000_000 = .established := rfl
theorem responsible_person_fine_above_edge :
    financialInstitutionResponsiblePersonFineBand.expected 1_000_001 = .negated := rfl

/-! ## 第86条：五年内未被发现不再给予行政处罚 -/

@[legal_source] def art86p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", 86, "1"⟩
  quotation := "违反税收法律、行政法规应当给予行政处罚的行为，在五年内未被发现的，不再给予行政处罚。"

@[legal_model] def fiveYearUnpunishedBar : LegalModel (Nat → Bool → FactStatus) :=
  ⟨{ source := art86p1
     methods := [.literal]
     conclusion := "违反税收法律、行政法规应当给予行政处罚的行为，在五年内未被发现的，不再给予行政处罚。"
     scopeNote := "只核验经过年数与是否在五年内被发现两个条件；起算日、发现之日和连续状态认定留作外部事实。"
     externalFacts := ["自违法行为发生之日起经过的年数；该行为是否在五年内被发现。"] },
   fun yearsElapsed discoveredWithinFiveYears =>
     if !discoveredWithinFiveYears && 5 ≤ yearsElapsed then .established else .negated⟩

theorem five_years_undiscovered_bar_triggered :
    fiveYearUnpunishedBar.expected 5 false = .established := rfl
theorem four_years_undiscovered_not_barred :
    fiveYearUnpunishedBar.expected 4 false = .negated := rfl
theorem five_years_but_discovered_not_barred :
    fiveYearUnpunishedBar.expected 5 true = .negated := rfl
theorem six_years_undiscovered_bar_triggered :
    fiveYearUnpunishedBar.expected 6 false = .established := rfl
theorem zero_years_undiscovered_not_barred :
    fiveYearUnpunishedBar.expected 0 false = .negated := rfl

/-! ## 全称充要刻画

以下定理对每个 `@[legal_model]` 的输入作全称量化，并给出返回 `.established` 的充要条件；
设有正数守卫的罚款带另给出返回 `.undetermined` 的充要条件。点值算例仅作可读示例，不替代下述全称定理。 -/

theorem unregistered_business_assessment_duty_iff (unregistered temporary : Bool) :
    unregisteredBusinessAssessmentDuty.expected unregistered temporary = .established ↔
      (unregistered || temporary) = true := by
  by_cases h : (unregistered || temporary) = true <;>
    simp_all [unregisteredBusinessAssessmentDuty]

theorem unregistered_seizure_allowed_iff (coveredSubject refusesPayment : Bool) :
    unregisteredSeizureAllowed.expected coveredSubject refusesPayment = .established ↔
      (coveredSubject && refusesPayment) = true := by
  by_cases h : (coveredSubject && refusesPayment) = true <;>
    simp_all [unregisteredSeizureAllowed]

theorem seizure_release_after_payment_iff (seized paidAfter : Bool) :
    seizureReleaseAfterPayment.expected seized paidAfter = .established ↔
      (seized && paidAfter) = true := by
  by_cases h : (seized && paidAfter) = true <;> simp_all [seizureReleaseAfterPayment]

theorem seizure_auction_after_approval_iff (stillUnpaid approved : Bool) :
    seizureAuctionAfterApproval.expected stillUnpaid approved = .established ↔
      (stillUnpaid && approved) = true := by
  by_cases h : (stillUnpaid && approved) = true <;> simp_all [seizureAuctionAfterApproval]

theorem lawful_preservation_or_enforcement_iff (statutory necessary : Bool) :
    lawfulPreservationOrEnforcement.expected statutory necessary = .established ↔
      (statutory && !necessary) = true := by
  by_cases h : (statutory && !necessary) = true <;>
    simp_all [lawfulPreservationOrEnforcement]

theorem unlawful_measure_compensation_iff
    (protectedSubject abusive improper loss : Bool) :
    unlawfulMeasureCompensation.expected protectedSubject abusive improper loss = .established ↔
      (protectedSubject && (abusive || improper) && loss) = true := by
  by_cases h : (protectedSubject && (abusive || improper) && loss) = true <;>
    simp_all [unlawfulMeasureCompensation]

theorem exit_tax_clearance_duty_iff (owesTax needsExit : Bool) :
    exitTaxClearanceDuty.expected owesTax needsExit = .established ↔
      (owesTax && needsExit) = true := by
  by_cases h : (owesTax && needsExit) = true <;> simp_all [exitTaxClearanceDuty]

theorem exit_block_notice_allowed_iff (owesTax needsExit settledOrGuaranteed : Bool) :
    exitBlockNoticeAllowed.expected owesTax needsExit settledOrGuaranteed = .established ↔
      (owesTax && needsExit && !settledOrGuaranteed) = true := by
  by_cases h : (owesTax && needsExit && !settledOrGuaranteed) = true <;>
    simp_all [exitBlockNoticeAllowed]

theorem tax_priority_over_unsecured_claim_iff
    (taxClaim unsecuredClaim statutoryException : Bool) :
    taxPriorityOverUnsecuredClaim.expected taxClaim unsecuredClaim statutoryException = .established ↔
      (taxClaim && unsecuredClaim && !statutoryException) = true := by
  by_cases h : (taxClaim && unsecuredClaim && !statutoryException) = true <;>
    simp_all [taxPriorityOverUnsecuredClaim]

theorem tax_priority_over_security_interests_iff
    (arrearsBeforeSecurity securityInterestExists : Bool) :
    taxPriorityOverSecurityInterests.expected arrearsBeforeSecurity securityInterestExists = .established ↔
      (arrearsBeforeSecurity && securityInterestExists) = true := by
  by_cases h : (arrearsBeforeSecurity && securityInterestExists) = true <;>
    simp_all [taxPriorityOverSecurityInterests]

theorem tax_priority_over_fine_or_confiscation_iff (taxArrears fineOrConfiscation : Bool) :
    taxPriorityOverFineOrConfiscation.expected taxArrears fineOrConfiscation = .established ↔
      (taxArrears && fineOrConfiscation) = true := by
  by_cases h : (taxArrears && fineOrConfiscation) = true <;>
    simp_all [taxPriorityOverFineOrConfiscation]

theorem tax_arrears_publication_duty_iff (hasArrears : Bool) :
    taxArrearsPublicationDuty.expected hasArrears = .established ↔ hasArrears = true := by
  by_cases h : hasArrears = true <;> simp_all [taxArrearsPublicationDuty]

theorem merger_division_report_and_payment_duty_iff (mergerOrDivision : Bool) :
    mergerDivisionReportAndPaymentDuty.expected mergerOrDivision = .established ↔
      mergerOrDivision = true := by
  by_cases h : mergerOrDivision = true <;>
    simp_all [mergerDivisionReportAndPaymentDuty]

theorem merger_successor_liability_iff (isMerger unpaidAtMerger : Bool) :
    mergerSuccessorLiability.expected isMerger unpaidAtMerger = .established ↔
      (isMerger && unpaidAtMerger) = true := by
  by_cases h : (isMerger && unpaidAtMerger) = true <;>
    simp_all [mergerSuccessorLiability]

theorem division_joint_liability_iff (isDivision unpaidAtDivision : Bool) :
    divisionJointLiability.expected isDivision unpaidAtDivision = .established ↔
      (isDivision && unpaidAtDivision) = true := by
  by_cases h : (isDivision && unpaidAtDivision) = true <;>
    simp_all [divisionJointLiability]

theorem inspection_category_covered_iff
    (books premises documents inquiries transport bankAccounts : Bool) :
    inspectionCategoryCovered.expected books premises documents inquiries transport bankAccounts = .established ↔
      (books || premises || documents || inquiries || transport || bankAccounts) = true := by
  by_cases h : (books || premises || documents || inquiries || transport || bankAccounts) = true <;>
    simp_all [inspectionCategoryCovered]

theorem ordinary_bank_account_inquiry_allowed_iff
    (coveredSubject countyApproval unifiedPermit : Bool) :
    ordinaryBankAccountInquiryAllowed.expected coveredSubject countyApproval unifiedPermit = .established ↔
      (coveredSubject && countyApproval && unifiedPermit) = true := by
  by_cases h : (coveredSubject && countyApproval && unifiedPermit) = true <;>
    simp_all [ordinaryBankAccountInquiryAllowed]

theorem suspected_case_savings_inquiry_allowed_iff
    (investigatingCase prefectureApproval suspectSavings : Bool) :
    suspectedCaseSavingsInquiryAllowed.expected investigatingCase prefectureApproval suspectSavings = .established ↔
      (investigatingCase && prefectureApproval && suspectSavings) = true := by
  by_cases h : (investigatingCase && prefectureApproval && suspectSavings) = true <;>
    simp_all [suspectedCaseSavingsInquiryAllowed]

theorem inspection_data_use_lawful_iff (usedOutsideTax : Bool) :
    inspectionDataUseLawful.expected usedOutsideTax = .established ↔
      usedOutsideTax = false := by
  cases usedOutsideTax <;> simp [inspectionDataUseLawful]

theorem refusal_right_on_credentials_missing_iff (certificateShown noticeShown : Bool) :
    refusalRightOnCredentialsMissing.expected certificateShown noticeShown = .established ↔
      (certificateShown && noticeShown) = false := by
  cases certificateShown <;> cases noticeShown <;> simp_all [refusalRightOnCredentialsMissing]

theorem inspection_confidentiality_breach_iff (unlawfulDisclosure : Bool) :
    inspectionConfidentialityBreach.expected unlawfulDisclosure = .established ↔
      unlawfulDisclosure = true := by
  by_cases h : unlawfulDisclosure = true <;> simp_all [inspectionConfidentialityBreach]

theorem registration_violation_established_iff (f : RegistrationViolationFacts) :
    registrationViolationEstablished.expected f = .established ↔
      hasRegistrationViolation f = true := by
  by_cases h : hasRegistrationViolation f = true <;> simp_all [registrationViolationEstablished]

theorem registration_violation_fine_band_iff (serious : Bool) (fine : Nat) :
    registrationViolationFineBand.expected serious fine = .established ↔
      (if serious then 200_000 ≤ fine ∧ fine ≤ 1_000_000
       else 0 < fine ∧ fine ≤ 200_000) := by
  cases serious
  · by_cases h0 : fine = 0
    · subst h0; simp_all [registrationViolationFineBand]
    · have hpos : 0 < fine := Nat.pos_of_ne_zero h0
      by_cases h : fine ≤ 200_000 <;> simp_all [registrationViolationFineBand]
  · by_cases h : 200_000 ≤ fine ∧ fine ≤ 1_000_000 <;>
      simp_all [registrationViolationFineBand]

theorem registration_violation_fine_band_undetermined_iff (serious : Bool) (fine : Nat) :
    registrationViolationFineBand.expected serious fine = .undetermined ↔
      serious = false ∧ fine = 0 := by
  cases serious
  · by_cases h0 : fine = 0
    · subst h0; simp [registrationViolationFineBand]
    · simp [registrationViolationFineBand, h0]
      split <;> simp
  · simp [registrationViolationFineBand]
    split <;> simp

theorem license_revocation_condition_iff (refusesRegistration stillFailsAfterOrder : Bool) :
    licenseRevocationCondition.expected refusesRegistration stillFailsAfterOrder = .established ↔
      (refusesRegistration && stillFailsAfterOrder) = true := by
  by_cases h : (refusesRegistration && stillFailsAfterOrder) = true <;>
    simp_all [licenseRevocationCondition]

theorem registration_certificate_fine_band_iff (serious : Bool) (fine : Nat) :
    registrationCertificateFineBand.expected serious fine = .established ↔
      (if serious then 1_000_000 ≤ fine ∧ fine ≤ 5_000_000
       else 200_000 ≤ fine ∧ fine ≤ 1_000_000) := by
  cases serious
  · by_cases h : 200_000 ≤ fine ∧ fine ≤ 1_000_000 <;>
      simp_all [registrationCertificateFineBand]
  · by_cases h : 1_000_000 ≤ fine ∧ fine ≤ 5_000_000 <;>
      simp_all [registrationCertificateFineBand]

theorem late_filing_established_iff (taxpayerLate withholderLate : Bool) :
    lateFilingEstablished.expected taxpayerLate withholderLate = .established ↔
      (taxpayerLate || withholderLate) = true := by
  by_cases h : (taxpayerLate || withholderLate) = true <;>
    simp_all [lateFilingEstablished]

theorem late_filing_fine_band_iff (serious : Bool) (fine : Nat) :
    lateFilingFineBand.expected serious fine = .established ↔
      (if serious then 200_000 ≤ fine ∧ fine ≤ 1_000_000
       else 0 < fine ∧ fine ≤ 200_000) := by
  cases serious
  · by_cases h0 : fine = 0
    · subst h0; simp_all [lateFilingFineBand]
    · have hpos : 0 < fine := Nat.pos_of_ne_zero h0
      by_cases h : fine ≤ 200_000 <;> simp_all [lateFilingFineBand]
  · by_cases h : 200_000 ≤ fine ∧ fine ≤ 1_000_000 <;>
      simp_all [lateFilingFineBand]

theorem late_filing_fine_band_undetermined_iff (serious : Bool) (fine : Nat) :
    lateFilingFineBand.expected serious fine = .undetermined ↔
      serious = false ∧ fine = 0 := by
  cases serious
  · by_cases h0 : fine = 0
    · subst h0; simp [lateFilingFineBand]
    · simp [lateFilingFineBand, h0]
      split <;> simp
  · simp [lateFilingFineBand]
    split <;> simp

theorem tax_evasion_established_iff (f : TaxEvasionFacts) :
    taxEvasionEstablished.expected f = .established ↔
      (hasEvasionMeans f && f.underpaidTax) = true := by
  by_cases h : (hasEvasionMeans f && f.underpaidTax) = true <;>
    simp_all [taxEvasionEstablished]

theorem tax_evasion_fine_band_iff (base fine : Nat) :
    taxEvasionFineBand.expected base fine = .established ↔
      0 < base ∧ base ≤ 2 * fine ∧ fine ≤ 5 * base := by
  by_cases h0 : base = 0
  · subst h0; simp_all [taxEvasionFineBand]
  · have hpos : 0 < base := Nat.pos_of_ne_zero h0
    by_cases h : base ≤ 2 * fine ∧ fine ≤ 5 * base <;>
      simp_all [taxEvasionFineBand]

theorem tax_evasion_fine_band_undetermined_iff (base fine : Nat) :
    taxEvasionFineBand.expected base fine = .undetermined ↔ base = 0 := by
  by_cases h0 : base = 0
  · subst h0; simp [taxEvasionFineBand]
  · simp [taxEvasionFineBand, h0]
    split <;> simp

theorem withholder_tax_evasion_established_iff (usesListedMeans underpaysWithheld : Bool) :
    withholderTaxEvasionEstablished.expected usesListedMeans underpaysWithheld = .established ↔
      (usesListedMeans && underpaysWithheld) = true := by
  by_cases h : (usesListedMeans && underpaysWithheld) = true <;>
    simp_all [withholderTaxEvasionEstablished]

theorem false_tax_basis_fine_iff (falseBasis : Bool) (fine : Nat) :
    falseTaxBasisFine.expected falseBasis fine = .established ↔
      falseBasis = true ∧ 0 < fine ∧ fine ≤ 5_000_000 := by
  cases falseBasis
  · simp_all [falseTaxBasisFine]
  · by_cases h0 : fine = 0
    · subst h0; simp_all [falseTaxBasisFine]
    · have hpos : 0 < fine := Nat.pos_of_ne_zero h0
      by_cases h : fine ≤ 5_000_000 <;> simp_all [falseTaxBasisFine]

theorem false_tax_basis_fine_undetermined_iff (falseBasis : Bool) (fine : Nat) :
    falseTaxBasisFine.expected falseBasis fine = .undetermined ↔
      falseBasis = true ∧ fine = 0 := by
  cases falseBasis
  · simp [falseTaxBasisFine]
  · by_cases h0 : fine = 0
    · subst h0; simp [falseTaxBasisFine]
    · simp [falseTaxBasisFine, h0]
      split <;> simp

theorem non_filing_underpayment_liability_iff (noFiling underpaid : Bool) :
    nonFilingUnderpaymentLiability.expected noFiling underpaid = .established ↔
      (noFiling && underpaid) = true := by
  by_cases h : (noFiling && underpaid) = true <;>
    simp_all [nonFilingUnderpaymentLiability]

theorem non_filing_penalty_band_iff (base fine : Nat) :
    nonFilingPenaltyBand.expected base fine = .established ↔
      0 < base ∧ base ≤ 2 * fine ∧ fine ≤ 5 * base := by
  by_cases h0 : base = 0
  · subst h0; simp_all [nonFilingPenaltyBand]
  · have hpos : 0 < base := Nat.pos_of_ne_zero h0
    by_cases h : base ≤ 2 * fine ∧ fine ≤ 5 * base <;>
      simp_all [nonFilingPenaltyBand]

theorem non_filing_penalty_band_undetermined_iff (base fine : Nat) :
    nonFilingPenaltyBand.expected base fine = .undetermined ↔ base = 0 := by
  by_cases h0 : base = 0
  · subst h0; simp [nonFilingPenaltyBand]
  · simp [nonFilingPenaltyBand, h0]
    split <;> simp

theorem hinder_recovery_established_iff (hasArrears transfersToHinder : Bool) :
    hinderRecoveryEstablished.expected hasArrears transfersToHinder = .established ↔
      (hasArrears && transfersToHinder) = true := by
  by_cases h : (hasArrears && transfersToHinder) = true <;>
    simp_all [hinderRecoveryEstablished]

theorem hinder_recovery_fine_band_iff (base fine : Nat) :
    hinderRecoveryFineBand.expected base fine = .established ↔
      0 < base ∧ base ≤ 2 * fine ∧ fine ≤ 5 * base := by
  by_cases h0 : base = 0
  · subst h0; simp_all [hinderRecoveryFineBand]
  · have hpos : 0 < base := Nat.pos_of_ne_zero h0
    by_cases h : base ≤ 2 * fine ∧ fine ≤ 5 * base <;>
      simp_all [hinderRecoveryFineBand]

theorem hinder_recovery_fine_band_undetermined_iff (base fine : Nat) :
    hinderRecoveryFineBand.expected base fine = .undetermined ↔ base = 0 := by
  by_cases h0 : base = 0
  · subst h0; simp [hinderRecoveryFineBand]
  · simp [hinderRecoveryFineBand, h0]
    split <;> simp

theorem export_refund_fraud_established_iff (deceptiveMeans obtainedRefund : Bool) :
    exportRefundFraudEstablished.expected deceptiveMeans obtainedRefund = .established ↔
      (deceptiveMeans && obtainedRefund) = true := by
  by_cases h : (deceptiveMeans && obtainedRefund) = true <;>
    simp_all [exportRefundFraudEstablished]

theorem export_refund_fraud_fine_band_iff (base fine : Nat) :
    exportRefundFraudFineBand.expected base fine = .established ↔
      0 < base ∧ base ≤ fine ∧ fine ≤ 5 * base := by
  by_cases h0 : base = 0
  · subst h0; simp_all [exportRefundFraudFineBand]
  · have hpos : 0 < base := Nat.pos_of_ne_zero h0
    by_cases h : base ≤ fine ∧ fine ≤ 5 * base <;>
      simp_all [exportRefundFraudFineBand]

theorem export_refund_fraud_fine_band_undetermined_iff (base fine : Nat) :
    exportRefundFraudFineBand.expected base fine = .undetermined ↔ base = 0 := by
  by_cases h0 : base = 0
  · subst h0; simp [exportRefundFraudFineBand]
  · simp [exportRefundFraudFineBand, h0]
    split <;> simp

theorem export_refund_suspension_allowed_iff (fraudEstablished withinSpecifiedPeriod : Bool) :
    exportRefundSuspensionAllowed.expected fraudEstablished withinSpecifiedPeriod = .established ↔
      (fraudEstablished && withinSpecifiedPeriod) = true := by
  by_cases h : (fraudEstablished && withinSpecifiedPeriod) = true <;>
    simp_all [exportRefundSuspensionAllowed]

theorem tax_resistance_established_iff (violenceOrThreat refusesTax : Bool) :
    taxResistanceEstablished.expected violenceOrThreat refusesTax = .established ↔
      (violenceOrThreat && refusesTax) = true := by
  by_cases h : (violenceOrThreat && refusesTax) = true <;>
    simp_all [taxResistanceEstablished]

theorem minor_tax_resistance_fine_band_iff
    (minorNoCrime : Bool) (base fine : Nat) :
    minorTaxResistanceFineBand.expected minorNoCrime base fine = .established ↔
      minorNoCrime = true ∧ 0 < base ∧ base ≤ fine ∧ fine ≤ 5 * base := by
  cases minorNoCrime
  · simp_all [minorTaxResistanceFineBand]
  · by_cases h0 : base = 0
    · subst h0; simp_all [minorTaxResistanceFineBand]
    · have hpos : 0 < base := Nat.pos_of_ne_zero h0
      by_cases h : base ≤ fine ∧ fine ≤ 5 * base <;>
        simp_all [minorTaxResistanceFineBand]

theorem minor_tax_resistance_fine_band_undetermined_iff
    (minorNoCrime : Bool) (base fine : Nat) :
    minorTaxResistanceFineBand.expected minorNoCrime base fine = .undetermined ↔
      minorNoCrime = true ∧ base = 0 := by
  cases minorNoCrime
  · simp [minorTaxResistanceFineBand]
  · by_cases h0 : base = 0
    · subst h0; simp [minorTaxResistanceFineBand]
    · simp [minorTaxResistanceFineBand, h0]
      split <;> simp

theorem overdue_after_order_liability_iff (failedOriginalPeriod stillUnpaidAfterOrder : Bool) :
    overdueAfterOrderLiability.expected failedOriginalPeriod stillUnpaidAfterOrder = .established ↔
      (failedOriginalPeriod && stillUnpaidAfterOrder) = true := by
  by_cases h : (failedOriginalPeriod && stillUnpaidAfterOrder) = true <;>
    simp_all [overdueAfterOrderLiability]

theorem overdue_after_order_fine_band_iff (base fine : Nat) :
    overdueAfterOrderFineBand.expected base fine = .established ↔
      0 < base ∧ base ≤ 2 * fine ∧ fine ≤ 5 * base := by
  by_cases h0 : base = 0
  · subst h0; simp_all [overdueAfterOrderFineBand]
  · have hpos : 0 < base := Nat.pos_of_ne_zero h0
    by_cases h : base ≤ 2 * fine ∧ fine ≤ 5 * base <;>
      simp_all [overdueAfterOrderFineBand]

theorem overdue_after_order_fine_band_undetermined_iff (base fine : Nat) :
    overdueAfterOrderFineBand.expected base fine = .undetermined ↔ base = 0 := by
  by_cases h0 : base = 0
  · subst h0; simp [overdueAfterOrderFineBand]
  · simp [overdueAfterOrderFineBand, h0]
    split <;> simp

theorem inspection_obstruction_established_iff
    (evades refuses otherwiseObstructs : Bool) :
    inspectionObstructionEstablished.expected evades refuses otherwiseObstructs = .established ↔
      (evades || refuses || otherwiseObstructs) = true := by
  by_cases h : (evades || refuses || otherwiseObstructs) = true <;>
    simp_all [inspectionObstructionEstablished]

theorem inspection_obstruction_fine_band_iff (serious : Bool) (fine : Nat) :
    inspectionObstructionFineBand.expected serious fine = .established ↔
      (if serious then 1_000_000 ≤ fine ∧ fine ≤ 5_000_000
       else 0 < fine ∧ fine ≤ 1_000_000) := by
  cases serious
  · by_cases h0 : fine = 0
    · subst h0; simp_all [inspectionObstructionFineBand]
    · have hpos : 0 < fine := Nat.pos_of_ne_zero h0
      by_cases h : fine ≤ 1_000_000 <;> simp_all [inspectionObstructionFineBand]
  · by_cases h : 1_000_000 ≤ fine ∧ fine ≤ 5_000_000 <;>
      simp_all [inspectionObstructionFineBand]

theorem inspection_obstruction_fine_band_undetermined_iff (serious : Bool) (fine : Nat) :
    inspectionObstructionFineBand.expected serious fine = .undetermined ↔
      serious = false ∧ fine = 0 := by
  cases serious
  · by_cases h0 : fine = 0
    · subst h0; simp [inspectionObstructionFineBand]
    · simp [inspectionObstructionFineBand, h0]
      split <;> simp
  · simp [inspectionObstructionFineBand]
    split <;> simp

theorem financial_institution_violation_iff (f : FinancialObstructionFacts) :
    financialInstitutionViolation.expected f = .established ↔
      (hasFinancialObstruction f && f.causesTaxLoss) = true := by
  by_cases h : (hasFinancialObstruction f && f.causesTaxLoss) = true <;>
    simp_all [financialInstitutionViolation]

theorem financial_institution_fine_band_iff (fine : Nat) :
    financialInstitutionFineBand.expected fine = .established ↔
      10_000_000 ≤ fine ∧ fine ≤ 50_000_000 := by
  by_cases h : 10_000_000 ≤ fine ∧ fine ≤ 50_000_000 <;>
    simp_all [financialInstitutionFineBand]

theorem financial_institution_responsible_person_fine_band_iff (fine : Nat) :
    financialInstitutionResponsiblePersonFineBand.expected fine = .established ↔
      100_000 ≤ fine ∧ fine ≤ 1_000_000 := by
  by_cases h : 100_000 ≤ fine ∧ fine ≤ 1_000_000 <;>
    simp_all [financialInstitutionResponsiblePersonFineBand]

theorem five_year_unpunished_bar_iff (yearsElapsed : Nat) (discoveredWithinFiveYears : Bool) :
    fiveYearUnpunishedBar.expected yearsElapsed discoveredWithinFiveYears = .established ↔
      discoveredWithinFiveYears = false ∧ 5 ≤ yearsElapsed := by
  by_cases h : discoveredWithinFiveYears = false ∧ 5 ≤ yearsElapsed <;>
    simp_all [fiveYearUnpunishedBar]

@[legal_model, legal_non_action] inductive TaxNormRecord where
  | tax_norm_art37_p1_r0
  | tax_norm_art37_p1_r1
  | tax_norm_art37_p1_r2
  | tax_norm_art37_p1_r3
  | tax_norm_art42_p1_r0
  | tax_norm_art42_p1_r1
  | tax_norm_art43_p1_r0
  | tax_norm_art44_p1_r0
  | tax_norm_art44_p1_r1
  | tax_norm_art45_p1_r0
  | tax_norm_art45_p1_r1
  | tax_norm_art45_p2_r2
  | tax_norm_art45_p3_r3
  | tax_norm_art48_p1_r0
  | tax_norm_art48_p1_r1
  | tax_norm_art48_p1_r2
  | tax_norm_art54_p1_r0
  | tax_norm_art54_p1_r1
  | tax_norm_art54_p1_r2
  | tax_norm_art54_p1_r3
  | tax_norm_art54_p1_r4
  | tax_norm_art54_p1_r5
  | tax_norm_art54_p1_r6
  | tax_norm_art54_p1_r7
  | tax_norm_art54_p1_r8
  | tax_norm_art59_p1_r0
  | tax_norm_art59_p1_r1
  | tax_norm_art60_p1_r0
  | tax_norm_art60_p1_r1
  | tax_norm_art60_p1_r2
  | tax_norm_art60_p1_r3
  | tax_norm_art60_p1_r4
  | tax_norm_art60_p1_r5
  | tax_norm_art60_p2_r6
  | tax_norm_art60_p3_r7
  | tax_norm_art62_p1_r0
  | tax_norm_art63_p1_r0
  | tax_norm_art63_p1_r1
  | tax_norm_art63_p2_r2
  | tax_norm_art64_p1_r0
  | tax_norm_art64_p2_r1
  | tax_norm_art65_p1_r0
  | tax_norm_art66_p1_r0
  | tax_norm_art66_p2_r1
  | tax_norm_art67_p1_r0
  | tax_norm_art67_p1_r1
  | tax_norm_art68_p1_r0
  | tax_norm_art70_p1_r0
  | tax_norm_art73_p1_r0
  | tax_norm_art86_p1_r0
  deriving DecidableEq, Repr

@[legal_model] def tax_norm_art37_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 37, "1"⟩, quotation := "对未按照规定办理税务登记的从事生产、经营的纳税人以及临时从事经营的纳税人，由税务机关核定其应纳税额，责令缴纳" } "实际记录：核定应纳税额，责令缴纳" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art37_p1_r0]

@[legal_model] def tax_norm_art37_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art37_p1_r0Model :=
  tax_norm_art37_p1_r0Model.mapSingleExplicit "对未按照规定办理税务登记的从事生产、经营的纳税人以及临时从事经营的纳税人，由税务机关核定其应纳税额，责令缴纳" [.tax_norm_art37_p1_r0]

@[norm_projection] def tax_norm_art37_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art37_p1_r0Model :=
  { relation := .authority
    prerequisites := ["未按照规定办理税务登记的从事生产、经营的纳税人以及临时从事经营的纳税人"]
    actor := "税务机关"
    decode := tax_norm_art37_p1_r0Mapping.decodeExact "核定应纳税额，责令缴纳" "对未按照规定办理税务登记的从事生产、经营的纳税人以及临时从事经营的纳税人，由税务机关核定其应纳税额，责令缴纳"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art37_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 37, "1"⟩, quotation := "不缴纳的，税务机关可以扣押其价值相当于应纳税款的商品、货物。" } "实际记录：扣押其价值相当于应纳税款的商品、货物" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art37_p1_r1]

@[legal_model] def tax_norm_art37_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art37_p1_r1Model :=
  tax_norm_art37_p1_r1Model.mapSingleExplicit "不缴纳的，税务机关可以扣押其价值相当于应纳税款的商品、货物。" [.tax_norm_art37_p1_r1]

@[norm_projection] def tax_norm_art37_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art37_p1_r1Model :=
  { relation := .authority
    prerequisites := ["不缴纳"]
    actor := "税务机关"
    quantityConstraint := some "价值相当于应纳税款"
    decode := tax_norm_art37_p1_r1Mapping.decodeExact "扣押其价值相当于应纳税款的商品、货物" "不缴纳的，税务机关可以扣押其价值相当于应纳税款的商品、货物。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art37_p1_r2Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 37, "1"⟩, quotation := "扣押后缴纳应纳税款的，税务机关必须立即解除扣押，并归还所扣押的商品、货物" } "实际记录：立即解除扣押，并归还所扣押的商品、货物" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art37_p1_r2]

@[legal_model] def tax_norm_art37_p1_r2Mapping : LegalModel.EnumerationMapping tax_norm_art37_p1_r2Model :=
  tax_norm_art37_p1_r2Model.mapSingleExplicit "扣押后缴纳应纳税款的，税务机关必须立即解除扣押，并归还所扣押的商品、货物" [.tax_norm_art37_p1_r2]

@[norm_projection] def tax_norm_art37_p1_r2Projection : LegalModel.EnumerationProjection tax_norm_art37_p1_r2Model :=
  { relation := .duty
    prerequisites := ["扣押后缴纳应纳税款的"]
    actor := "税务机关"
    proceduralTiming := some "立即"
    decode := tax_norm_art37_p1_r2Mapping.decodeExact "立即解除扣押，并归还所扣押的商品、货物" "扣押后缴纳应纳税款的，税务机关必须立即解除扣押，并归还所扣押的商品、货物"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art37_p1_r3Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 37, "1"⟩, quotation := "扣押后仍不缴纳应纳税款的，经县以上税务局（分局）局长批准，依法拍卖或者变卖所扣押的商品、货物，以拍卖或者变卖所得抵缴税款。" } "实际记录：依法拍卖或者变卖所扣押的商品、货物，以拍卖或者变卖所得抵缴税款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art37_p1_r3]

@[legal_model] def tax_norm_art37_p1_r3Mapping : LegalModel.EnumerationMapping tax_norm_art37_p1_r3Model :=
  tax_norm_art37_p1_r3Model.mapSingleExplicit "扣押后仍不缴纳应纳税款的，经县以上税务局（分局）局长批准，依法拍卖或者变卖所扣押的商品、货物，以拍卖或者变卖所得抵缴税款。" [.tax_norm_art37_p1_r3]

@[norm_projection] def tax_norm_art37_p1_r3Projection : LegalModel.EnumerationProjection tax_norm_art37_p1_r3Model :=
  { relation := .authority
    prerequisites := ["扣押后仍不缴纳应纳税款的", "经县以上税务局（分局）局长批准"]
    actor := "税务机关"
    decode := tax_norm_art37_p1_r3Mapping.decodeExact "依法拍卖或者变卖所扣押的商品、货物，以拍卖或者变卖所得抵缴税款" "扣押后仍不缴纳应纳税款的，经县以上税务局（分局）局长批准，依法拍卖或者变卖所扣押的商品、货物，以拍卖或者变卖所得抵缴税款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art42_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 42, "1"⟩, quotation := "税务机关采取税收保全措施和强制执行措施必须依照法定权限和法定程序" } "实际记录：依照法定权限和法定程序采取税收保全措施和强制执行措施" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art42_p1_r0]

@[legal_model] def tax_norm_art42_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art42_p1_r0Model :=
  tax_norm_art42_p1_r0Model.mapSingleExplicit "税务机关采取税收保全措施和强制执行措施必须依照法定权限和法定程序" [.tax_norm_art42_p1_r0]

@[norm_projection] def tax_norm_art42_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art42_p1_r0Model :=
  { relation := .duty
    prerequisites := ["采取税收保全措施和强制执行措施"]
    actor := "税务机关"
    decode := tax_norm_art42_p1_r0Mapping.decodeExact "依照法定权限和法定程序采取税收保全措施和强制执行措施" "税务机关采取税收保全措施和强制执行措施必须依照法定权限和法定程序"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art42_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 42, "1"⟩, quotation := "不得查封、扣押纳税人个人及其所扶养家属维持生活必需的住房和用品。" } "实际记录：不得查封、扣押纳税人个人及其所扶养家属维持生活必需的住房和用品" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art42_p1_r1]

@[legal_model] def tax_norm_art42_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art42_p1_r1Model :=
  tax_norm_art42_p1_r1Model.mapSingleExplicit "不得查封、扣押纳税人个人及其所扶养家属维持生活必需的住房和用品。" [.tax_norm_art42_p1_r1]

@[norm_projection] def tax_norm_art42_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art42_p1_r1Model :=
  { relation := .prohibition
    actor := "税务机关"
    decode := tax_norm_art42_p1_r1Mapping.decodeExact "不得查封、扣押纳税人个人及其所扶养家属维持生活必需的住房和用品" "不得查封、扣押纳税人个人及其所扶养家属维持生活必需的住房和用品。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art43_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 43, "1"⟩, quotation := "税务机关滥用职权违法采取税收保全措施、强制执行措施，或者采取税收保全措施、强制执行措施不当，使纳税人、扣缴义务人或者纳税担保人的合法权益遭受损失的，应当依法承担赔偿责任。" } "实际记录：依法承担赔偿责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art43_p1_r0]

@[legal_model] def tax_norm_art43_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art43_p1_r0Model :=
  tax_norm_art43_p1_r0Model.mapSingleExplicit "税务机关滥用职权违法采取税收保全措施、强制执行措施，或者采取税收保全措施、强制执行措施不当，使纳税人、扣缴义务人或者纳税担保人的合法权益遭受损失的，应当依法承担赔偿责任。" [.tax_norm_art43_p1_r0]

@[norm_projection] def tax_norm_art43_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art43_p1_r0Model :=
  { relation := .duty
    prerequisites := ["滥用职权违法采取税收保全措施、强制执行措施，或者采取税收保全措施、强制执行措施不当", "使纳税人、扣缴义务人或者纳税担保人的合法权益遭受损失"]
    actor := "税务机关"
    decode := tax_norm_art43_p1_r0Mapping.decodeExact "依法承担赔偿责任" "税务机关滥用职权违法采取税收保全措施、强制执行措施，或者采取税收保全措施、强制执行措施不当，使纳税人、扣缴义务人或者纳税担保人的合法权益遭受损失的，应当依法承担赔偿责任。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art44_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 44, "1"⟩, quotation := "欠缴税款的纳税人或者他的法定代表人需要出境的，应当在出境前向税务机关结清应纳税款、滞纳金或者提供担保。" } "实际记录：在出境前向税务机关结清应纳税款、滞纳金或者提供担保" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art44_p1_r0]

@[legal_model] def tax_norm_art44_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art44_p1_r0Model :=
  tax_norm_art44_p1_r0Model.mapSingleExplicit "欠缴税款的纳税人或者他的法定代表人需要出境的，应当在出境前向税务机关结清应纳税款、滞纳金或者提供担保。" [.tax_norm_art44_p1_r0]

@[norm_projection] def tax_norm_art44_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art44_p1_r0Model :=
  { relation := .duty
    prerequisites := ["需要出境"]
    actor := "欠缴税款的纳税人或者他的法定代表人"
    proceduralTiming := some "出境前"
    decode := tax_norm_art44_p1_r0Mapping.decodeExact "在出境前向税务机关结清应纳税款、滞纳金或者提供担保" "欠缴税款的纳税人或者他的法定代表人需要出境的，应当在出境前向税务机关结清应纳税款、滞纳金或者提供担保。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art44_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 44, "1"⟩, quotation := "未结清税款、滞纳金，又不提供担保的，税务机关可以通知出境管理机关阻止其出境。" } "实际记录：通知出境管理机关阻止其出境" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art44_p1_r1]

@[legal_model] def tax_norm_art44_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art44_p1_r1Model :=
  tax_norm_art44_p1_r1Model.mapSingleExplicit "未结清税款、滞纳金，又不提供担保的，税务机关可以通知出境管理机关阻止其出境。" [.tax_norm_art44_p1_r1]

@[norm_projection] def tax_norm_art44_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art44_p1_r1Model :=
  { relation := .authority
    prerequisites := ["未结清税款、滞纳金，又不提供担保"]
    actor := "税务机关"
    decode := tax_norm_art44_p1_r1Mapping.decodeExact "通知出境管理机关阻止其出境" "未结清税款、滞纳金，又不提供担保的，税务机关可以通知出境管理机关阻止其出境。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art45_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 45, "1"⟩, quotation := "税务机关征收税款，税收优先于无担保债权，法律另有规定的除外" } "实际记录：税收优先于无担保债权" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art45_p1_r0]

@[legal_model] def tax_norm_art45_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art45_p1_r0Model :=
  tax_norm_art45_p1_r0Model.mapSingleExplicit "税务机关征收税款，税收优先于无担保债权，法律另有规定的除外" [.tax_norm_art45_p1_r0]

@[norm_projection] def tax_norm_art45_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art45_p1_r0Model :=
  { relation := .other
    prerequisites := ["税务机关征收税款"]
    exceptions := ["法律另有规定的除外"]
    actor := "税务机关"
    decode := tax_norm_art45_p1_r0Mapping.decodeExact "税收优先于无担保债权" "税务机关征收税款，税收优先于无担保债权，法律另有规定的除外"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art45_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 45, "1"⟩, quotation := "纳税人欠缴的税款发生在纳税人以其财产设定抵押、质押或者纳税人的财产被留置之前的，税收应当先于抵押权、质权、留置权执行。" } "实际记录：税收应当先于抵押权、质权、留置权执行" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art45_p1_r1]

@[legal_model] def tax_norm_art45_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art45_p1_r1Model :=
  tax_norm_art45_p1_r1Model.mapSingleExplicit "纳税人欠缴的税款发生在纳税人以其财产设定抵押、质押或者纳税人的财产被留置之前的，税收应当先于抵押权、质权、留置权执行。" [.tax_norm_art45_p1_r1]

@[norm_projection] def tax_norm_art45_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art45_p1_r1Model :=
  { relation := .other
    prerequisites := ["纳税人欠缴的税款发生在纳税人以其财产设定抵押、质押或者纳税人的财产被留置之前"]
    actor := "税务机关"
    decode := tax_norm_art45_p1_r1Mapping.decodeExact "税收应当先于抵押权、质权、留置权执行" "纳税人欠缴的税款发生在纳税人以其财产设定抵押、质押或者纳税人的财产被留置之前的，税收应当先于抵押权、质权、留置权执行。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art45_p2_r2Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 45, "2"⟩, quotation := "纳税人欠缴税款，同时又被行政机关决定处以罚款、没收违法所得的，税收优先于罚款、没收违法所得。" } "实际记录：税收优先于罚款、没收违法所得" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art45_p2_r2]

@[legal_model] def tax_norm_art45_p2_r2Mapping : LegalModel.EnumerationMapping tax_norm_art45_p2_r2Model :=
  tax_norm_art45_p2_r2Model.mapSingleExplicit "纳税人欠缴税款，同时又被行政机关决定处以罚款、没收违法所得的，税收优先于罚款、没收违法所得。" [.tax_norm_art45_p2_r2]

@[norm_projection] def tax_norm_art45_p2_r2Projection : LegalModel.EnumerationProjection tax_norm_art45_p2_r2Model :=
  { relation := .other
    prerequisites := ["纳税人欠缴税款，同时又被行政机关决定处以罚款、没收违法所得"]
    actor := "税务机关"
    decode := tax_norm_art45_p2_r2Mapping.decodeExact "税收优先于罚款、没收违法所得" "纳税人欠缴税款，同时又被行政机关决定处以罚款、没收违法所得的，税收优先于罚款、没收违法所得。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art45_p3_r3Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 45, "3"⟩, quotation := "税务机关应当对纳税人欠缴税款的情况定期予以公告。" } "实际记录：对纳税人欠缴税款的情况定期予以公告" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art45_p3_r3]

@[legal_model] def tax_norm_art45_p3_r3Mapping : LegalModel.EnumerationMapping tax_norm_art45_p3_r3Model :=
  tax_norm_art45_p3_r3Model.mapSingleExplicit "税务机关应当对纳税人欠缴税款的情况定期予以公告。" [.tax_norm_art45_p3_r3]

@[norm_projection] def tax_norm_art45_p3_r3Projection : LegalModel.EnumerationProjection tax_norm_art45_p3_r3Model :=
  { relation := .duty
    actor := "税务机关"
    proceduralTiming := some "定期"
    decode := tax_norm_art45_p3_r3Mapping.decodeExact "对纳税人欠缴税款的情况定期予以公告" "税务机关应当对纳税人欠缴税款的情况定期予以公告。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art48_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 48, "1"⟩, quotation := "纳税人有合并、分立情形的，应当向税务机关报告，并依法缴清税款。" } "实际记录：向税务机关报告，并依法缴清税款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art48_p1_r0]

@[legal_model] def tax_norm_art48_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art48_p1_r0Model :=
  tax_norm_art48_p1_r0Model.mapSingleExplicit "纳税人有合并、分立情形的，应当向税务机关报告，并依法缴清税款。" [.tax_norm_art48_p1_r0]

@[norm_projection] def tax_norm_art48_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art48_p1_r0Model :=
  { relation := .duty
    prerequisites := ["有合并、分立情形"]
    actor := "纳税人"
    decode := tax_norm_art48_p1_r0Mapping.decodeExact "向税务机关报告，并依法缴清税款" "纳税人有合并、分立情形的，应当向税务机关报告，并依法缴清税款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art48_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 48, "1"⟩, quotation := "纳税人合并时未缴清税款的，应当由合并后的纳税人继续履行未履行的纳税义务" } "实际记录：继续履行未履行的纳税义务" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art48_p1_r1]

@[legal_model] def tax_norm_art48_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art48_p1_r1Model :=
  tax_norm_art48_p1_r1Model.mapSingleExplicit "纳税人合并时未缴清税款的，应当由合并后的纳税人继续履行未履行的纳税义务" [.tax_norm_art48_p1_r1]

@[norm_projection] def tax_norm_art48_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art48_p1_r1Model :=
  { relation := .duty
    prerequisites := ["纳税人合并时未缴清税款"]
    actor := "合并后的纳税人"
    decode := tax_norm_art48_p1_r1Mapping.decodeExact "继续履行未履行的纳税义务" "纳税人合并时未缴清税款的，应当由合并后的纳税人继续履行未履行的纳税义务"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art48_p1_r2Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 48, "1"⟩, quotation := "纳税人分立时未缴清税款的，分立后的纳税人对未履行的纳税义务应当承担连带责任。" } "实际记录：对未履行的纳税义务承担连带责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art48_p1_r2]

@[legal_model] def tax_norm_art48_p1_r2Mapping : LegalModel.EnumerationMapping tax_norm_art48_p1_r2Model :=
  tax_norm_art48_p1_r2Model.mapSingleExplicit "纳税人分立时未缴清税款的，分立后的纳税人对未履行的纳税义务应当承担连带责任。" [.tax_norm_art48_p1_r2]

@[norm_projection] def tax_norm_art48_p1_r2Projection : LegalModel.EnumerationProjection tax_norm_art48_p1_r2Model :=
  { relation := .duty
    prerequisites := ["纳税人分立时未缴清税款"]
    actor := "分立后的纳税人"
    decode := tax_norm_art48_p1_r2Mapping.decodeExact "对未履行的纳税义务承担连带责任" "纳税人分立时未缴清税款的，分立后的纳税人对未履行的纳税义务应当承担连带责任。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1"⟩, quotation := "税务机关有权进行下列税务检查：" } "实际记录：进行税务检查" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r0]

@[legal_model] def tax_norm_art54_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r0Model :=
  tax_norm_art54_p1_r0Model.mapSingleExplicit "税务机关有权进行下列税务检查：" [.tax_norm_art54_p1_r0]

@[norm_projection] def tax_norm_art54_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r0Model :=
  { relation := .authority
    actor := "税务机关"
    decode := tax_norm_art54_p1_r0Mapping.decodeExact "进行税务检查" "税务机关有权进行下列税务检查："
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1.1"⟩, quotation := "（一）检查纳税人的帐簿、记帐凭证、报表和有关资料，检查扣缴义务人代扣代缴、代收代缴税款帐簿、记帐凭证和有关资料；" } "实际记录：检查纳税人的帐簿、记帐凭证、报表和有关资料，检查扣缴义务人代扣代缴、代收代缴税款帐簿、记帐凭证和有关资料" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r1]

@[legal_model] def tax_norm_art54_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r1Model :=
  tax_norm_art54_p1_r1Model.mapSingleExplicit "（一）检查纳税人的帐簿、记帐凭证、报表和有关资料，检查扣缴义务人代扣代缴、代收代缴税款帐簿、记帐凭证和有关资料；" [.tax_norm_art54_p1_r1]

@[norm_projection] def tax_norm_art54_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r1Model :=
  { relation := .authority
    actor := "税务机关"
    decode := tax_norm_art54_p1_r1Mapping.decodeExact "检查纳税人的帐簿、记帐凭证、报表和有关资料，检查扣缴义务人代扣代缴、代收代缴税款帐簿、记帐凭证和有关资料" "（一）检查纳税人的帐簿、记帐凭证、报表和有关资料，检查扣缴义务人代扣代缴、代收代缴税款帐簿、记帐凭证和有关资料；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r2Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1.2"⟩, quotation := "（二）到纳税人的生产、经营场所和货物存放地检查纳税人应纳税的商品、货物或者其他财产，检查扣缴义务人与代扣代缴、代收代缴税款有关的经营情况；" } "实际记录：到纳税人的生产、经营场所和货物存放地检查纳税人应纳税的商品、货物或者其他财产，检查扣缴义务人与代扣代缴、代收代缴税款有关的经营情况" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r2]

@[legal_model] def tax_norm_art54_p1_r2Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r2Model :=
  tax_norm_art54_p1_r2Model.mapSingleExplicit "（二）到纳税人的生产、经营场所和货物存放地检查纳税人应纳税的商品、货物或者其他财产，检查扣缴义务人与代扣代缴、代收代缴税款有关的经营情况；" [.tax_norm_art54_p1_r2]

@[norm_projection] def tax_norm_art54_p1_r2Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r2Model :=
  { relation := .authority
    actor := "税务机关"
    decode := tax_norm_art54_p1_r2Mapping.decodeExact "到纳税人的生产、经营场所和货物存放地检查纳税人应纳税的商品、货物或者其他财产，检查扣缴义务人与代扣代缴、代收代缴税款有关的经营情况" "（二）到纳税人的生产、经营场所和货物存放地检查纳税人应纳税的商品、货物或者其他财产，检查扣缴义务人与代扣代缴、代收代缴税款有关的经营情况；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r3Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1.3"⟩, quotation := "（三）责成纳税人、扣缴义务人提供与纳税或者代扣代缴、代收代缴税款有关的文件、证明材料和有关资料；" } "实际记录：责成纳税人、扣缴义务人提供与纳税或者代扣代缴、代收代缴税款有关的文件、证明材料和有关资料" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r3]

@[legal_model] def tax_norm_art54_p1_r3Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r3Model :=
  tax_norm_art54_p1_r3Model.mapSingleExplicit "（三）责成纳税人、扣缴义务人提供与纳税或者代扣代缴、代收代缴税款有关的文件、证明材料和有关资料；" [.tax_norm_art54_p1_r3]

@[norm_projection] def tax_norm_art54_p1_r3Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r3Model :=
  { relation := .authority
    actor := "税务机关"
    decode := tax_norm_art54_p1_r3Mapping.decodeExact "责成纳税人、扣缴义务人提供与纳税或者代扣代缴、代收代缴税款有关的文件、证明材料和有关资料" "（三）责成纳税人、扣缴义务人提供与纳税或者代扣代缴、代收代缴税款有关的文件、证明材料和有关资料；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r4Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1.4"⟩, quotation := "（四）询问纳税人、扣缴义务人与纳税或者代扣代缴、代收代缴税款有关的问题和情况；" } "实际记录：询问纳税人、扣缴义务人与纳税或者代扣代缴、代收代缴税款有关的问题和情况" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r4]

@[legal_model] def tax_norm_art54_p1_r4Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r4Model :=
  tax_norm_art54_p1_r4Model.mapSingleExplicit "（四）询问纳税人、扣缴义务人与纳税或者代扣代缴、代收代缴税款有关的问题和情况；" [.tax_norm_art54_p1_r4]

@[norm_projection] def tax_norm_art54_p1_r4Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r4Model :=
  { relation := .authority
    actor := "税务机关"
    decode := tax_norm_art54_p1_r4Mapping.decodeExact "询问纳税人、扣缴义务人与纳税或者代扣代缴、代收代缴税款有关的问题和情况" "（四）询问纳税人、扣缴义务人与纳税或者代扣代缴、代收代缴税款有关的问题和情况；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r5Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1.5"⟩, quotation := "（五）到车站、码头、机场、邮政企业及其分支机构检查纳税人托运、邮寄应纳税商品、货物或者其他财产的有关单据、凭证和有关资料；" } "实际记录：到车站、码头、机场、邮政企业及其分支机构检查纳税人托运、邮寄应纳税商品、货物或者其他财产的有关单据、凭证和有关资料" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r5]

@[legal_model] def tax_norm_art54_p1_r5Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r5Model :=
  tax_norm_art54_p1_r5Model.mapSingleExplicit "（五）到车站、码头、机场、邮政企业及其分支机构检查纳税人托运、邮寄应纳税商品、货物或者其他财产的有关单据、凭证和有关资料；" [.tax_norm_art54_p1_r5]

@[norm_projection] def tax_norm_art54_p1_r5Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r5Model :=
  { relation := .authority
    actor := "税务机关"
    decode := tax_norm_art54_p1_r5Mapping.decodeExact "到车站、码头、机场、邮政企业及其分支机构检查纳税人托运、邮寄应纳税商品、货物或者其他财产的有关单据、凭证和有关资料" "（五）到车站、码头、机场、邮政企业及其分支机构检查纳税人托运、邮寄应纳税商品、货物或者其他财产的有关单据、凭证和有关资料；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r6Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1.6"⟩, quotation := "（六）经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户。" } "实际记录：经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r6]

@[legal_model] def tax_norm_art54_p1_r6Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r6Model :=
  tax_norm_art54_p1_r6Model.mapSingleExplicit "（六）经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户。" [.tax_norm_art54_p1_r6]

@[norm_projection] def tax_norm_art54_p1_r6Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r6Model :=
  { relation := .authority
    prerequisites := ["经县以上税务局（分局）局长批准", "凭全国统一格式的检查存款帐户许可证明"]
    actor := "税务机关"
    decode := tax_norm_art54_p1_r6Mapping.decodeExact "经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户" "（六）经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r7Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1"⟩, quotation := "税务机关在调查税收违法案件时，经设区的市、自治州以上税务局（分局）局长批准，可以查询案件涉嫌人员的储蓄存款。" } "实际记录：查询案件涉嫌人员的储蓄存款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r7]

@[legal_model] def tax_norm_art54_p1_r7Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r7Model :=
  tax_norm_art54_p1_r7Model.mapSingleExplicit "税务机关在调查税收违法案件时，经设区的市、自治州以上税务局（分局）局长批准，可以查询案件涉嫌人员的储蓄存款。" [.tax_norm_art54_p1_r7]

@[norm_projection] def tax_norm_art54_p1_r7Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r7Model :=
  { relation := .authority
    prerequisites := ["在调查税收违法案件时", "经设区的市、自治州以上税务局（分局）局长批准"]
    actor := "税务机关"
    decode := tax_norm_art54_p1_r7Mapping.decodeExact "查询案件涉嫌人员的储蓄存款" "税务机关在调查税收违法案件时，经设区的市、自治州以上税务局（分局）局长批准，可以查询案件涉嫌人员的储蓄存款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art54_p1_r8Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 54, "1"⟩, quotation := "税务机关查询所获得的资料，不得用于税收以外的用途。" } "实际记录：不得用于税收以外的用途" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art54_p1_r8]

@[legal_model] def tax_norm_art54_p1_r8Mapping : LegalModel.EnumerationMapping tax_norm_art54_p1_r8Model :=
  tax_norm_art54_p1_r8Model.mapSingleExplicit "税务机关查询所获得的资料，不得用于税收以外的用途。" [.tax_norm_art54_p1_r8]

@[norm_projection] def tax_norm_art54_p1_r8Projection : LegalModel.EnumerationProjection tax_norm_art54_p1_r8Model :=
  { relation := .prohibition
    prerequisites := ["税务机关查询所获得的资料"]
    actor := "税务机关"
    decode := tax_norm_art54_p1_r8Mapping.decodeExact "不得用于税收以外的用途" "税务机关查询所获得的资料，不得用于税收以外的用途。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art59_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 59, "1"⟩, quotation := "税务机关派出的人员进行税务检查时，应当出示税务检查证和税务检查通知书，并有责任为被检查人保守秘密；" } "实际记录：出示税务检查证和税务检查通知书，并有责任为被检查人保守秘密" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art59_p1_r0]

@[legal_model] def tax_norm_art59_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art59_p1_r0Model :=
  tax_norm_art59_p1_r0Model.mapSingleExplicit "税务机关派出的人员进行税务检查时，应当出示税务检查证和税务检查通知书，并有责任为被检查人保守秘密；" [.tax_norm_art59_p1_r0]

@[norm_projection] def tax_norm_art59_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art59_p1_r0Model :=
  { relation := .duty
    prerequisites := ["进行税务检查时"]
    actor := "税务机关派出的人员"
    decode := tax_norm_art59_p1_r0Mapping.decodeExact "出示税务检查证和税务检查通知书，并有责任为被检查人保守秘密" "税务机关派出的人员进行税务检查时，应当出示税务检查证和税务检查通知书，并有责任为被检查人保守秘密；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art59_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 59, "1"⟩, quotation := "未出示税务检查证和税务检查通知书的，被检查人有权拒绝检查。" } "实际记录：有权拒绝检查" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art59_p1_r1]

@[legal_model] def tax_norm_art59_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art59_p1_r1Model :=
  tax_norm_art59_p1_r1Model.mapSingleExplicit "未出示税务检查证和税务检查通知书的，被检查人有权拒绝检查。" [.tax_norm_art59_p1_r1]

@[norm_projection] def tax_norm_art59_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art59_p1_r1Model :=
  { relation := .right
    prerequisites := ["未出示税务检查证和税务检查通知书"]
    actor := "被检查人"
    decode := tax_norm_art59_p1_r1Mapping.decodeExact "有权拒绝检查" "未出示税务检查证和税务检查通知书的，被检查人有权拒绝检查。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art60_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "1"⟩, quotation := "纳税人有下列行为之一的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，处二千元以上一万元以下的罚款：" } "实际记录：由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，处二千元以上一万元以下的罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art60_p1_r0]

@[legal_model] def tax_norm_art60_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art60_p1_r0Model :=
  tax_norm_art60_p1_r0Model.mapSingleExplicit "纳税人有下列行为之一的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，处二千元以上一万元以下的罚款：" [.tax_norm_art60_p1_r0]

@[norm_projection] def tax_norm_art60_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art60_p1_r0Model :=
  { relation := .penalty
    prerequisites := ["有列举行为之一"]
    actor := "纳税人"
    quantityConstraint := some "二千元以下；二千元以上一万元以下"
    decode := tax_norm_art60_p1_r0Mapping.decodeExact "由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，处二千元以上一万元以下的罚款" "纳税人有下列行为之一的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，处二千元以上一万元以下的罚款："
    auditModelOmissions := true }

@[legal_model] def tax_norm_art60_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "1.1"⟩, quotation := "（一）未按照规定的期限申报办理税务登记、变更或者注销登记的；" } "实际记录：未按照规定的期限申报办理税务登记、变更或者注销登记的" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art60_p1_r1]

@[legal_model] def tax_norm_art60_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art60_p1_r1Model :=
  tax_norm_art60_p1_r1Model.mapSingleExplicit "（一）未按照规定的期限申报办理税务登记、变更或者注销登记的；" [.tax_norm_art60_p1_r1]

@[norm_projection] def tax_norm_art60_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art60_p1_r1Model :=
  { relation := .penalty
    actor := "纳税人"
    decode := tax_norm_art60_p1_r1Mapping.decodeExact "未按照规定的期限申报办理税务登记、变更或者注销登记的" "（一）未按照规定的期限申报办理税务登记、变更或者注销登记的；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art60_p1_r2Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "1.2"⟩, quotation := "（二）未按照规定设置、保管帐簿或者保管记帐凭证和有关资料的；" } "实际记录：未按照规定设置、保管帐簿或者保管记帐凭证和有关资料的" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art60_p1_r2]

@[legal_model] def tax_norm_art60_p1_r2Mapping : LegalModel.EnumerationMapping tax_norm_art60_p1_r2Model :=
  tax_norm_art60_p1_r2Model.mapSingleExplicit "（二）未按照规定设置、保管帐簿或者保管记帐凭证和有关资料的；" [.tax_norm_art60_p1_r2]

@[norm_projection] def tax_norm_art60_p1_r2Projection : LegalModel.EnumerationProjection tax_norm_art60_p1_r2Model :=
  { relation := .penalty
    actor := "纳税人"
    decode := tax_norm_art60_p1_r2Mapping.decodeExact "未按照规定设置、保管帐簿或者保管记帐凭证和有关资料的" "（二）未按照规定设置、保管帐簿或者保管记帐凭证和有关资料的；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art60_p1_r3Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "1.3"⟩, quotation := "（三）未按照规定将财务、会计制度或者财务、会计处理办法和会计核算软件报送税务机关备查的；" } "实际记录：未按照规定将财务、会计制度或者财务、会计处理办法和会计核算软件报送税务机关备查的" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art60_p1_r3]

@[legal_model] def tax_norm_art60_p1_r3Mapping : LegalModel.EnumerationMapping tax_norm_art60_p1_r3Model :=
  tax_norm_art60_p1_r3Model.mapSingleExplicit "（三）未按照规定将财务、会计制度或者财务、会计处理办法和会计核算软件报送税务机关备查的；" [.tax_norm_art60_p1_r3]

@[norm_projection] def tax_norm_art60_p1_r3Projection : LegalModel.EnumerationProjection tax_norm_art60_p1_r3Model :=
  { relation := .penalty
    actor := "纳税人"
    decode := tax_norm_art60_p1_r3Mapping.decodeExact "未按照规定将财务、会计制度或者财务、会计处理办法和会计核算软件报送税务机关备查的" "（三）未按照规定将财务、会计制度或者财务、会计处理办法和会计核算软件报送税务机关备查的；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art60_p1_r4Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "1.4"⟩, quotation := "（四）未按照规定将其全部银行帐号向税务机关报告的；" } "实际记录：未按照规定将其全部银行帐号向税务机关报告的" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art60_p1_r4]

@[legal_model] def tax_norm_art60_p1_r4Mapping : LegalModel.EnumerationMapping tax_norm_art60_p1_r4Model :=
  tax_norm_art60_p1_r4Model.mapSingleExplicit "（四）未按照规定将其全部银行帐号向税务机关报告的；" [.tax_norm_art60_p1_r4]

@[norm_projection] def tax_norm_art60_p1_r4Projection : LegalModel.EnumerationProjection tax_norm_art60_p1_r4Model :=
  { relation := .penalty
    actor := "纳税人"
    decode := tax_norm_art60_p1_r4Mapping.decodeExact "未按照规定将其全部银行帐号向税务机关报告的" "（四）未按照规定将其全部银行帐号向税务机关报告的；"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art60_p1_r5Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "1.5"⟩, quotation := "（五）未按照规定安装、使用税控装置，或者损毁或者擅自改动税控装置的。" } "实际记录：未按照规定安装、使用税控装置，或者损毁或者擅自改动税控装置的" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art60_p1_r5]

@[legal_model] def tax_norm_art60_p1_r5Mapping : LegalModel.EnumerationMapping tax_norm_art60_p1_r5Model :=
  tax_norm_art60_p1_r5Model.mapSingleExplicit "（五）未按照规定安装、使用税控装置，或者损毁或者擅自改动税控装置的。" [.tax_norm_art60_p1_r5]

@[norm_projection] def tax_norm_art60_p1_r5Projection : LegalModel.EnumerationProjection tax_norm_art60_p1_r5Model :=
  { relation := .penalty
    actor := "纳税人"
    decode := tax_norm_art60_p1_r5Mapping.decodeExact "未按照规定安装、使用税控装置，或者损毁或者擅自改动税控装置的" "（五）未按照规定安装、使用税控装置，或者损毁或者擅自改动税控装置的。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art60_p2_r6Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "2"⟩, quotation := "纳税人不办理税务登记的，由税务机关责令限期改正；逾期不改正的，经税务机关提请，由工商行政管理机关吊销其营业执照。" } "实际记录：由税务机关责令限期改正；逾期不改正的，经税务机关提请，由工商行政管理机关吊销其营业执照" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art60_p2_r6]

@[legal_model] def tax_norm_art60_p2_r6Mapping : LegalModel.EnumerationMapping tax_norm_art60_p2_r6Model :=
  tax_norm_art60_p2_r6Model.mapSingleExplicit "纳税人不办理税务登记的，由税务机关责令限期改正；逾期不改正的，经税务机关提请，由工商行政管理机关吊销其营业执照。" [.tax_norm_art60_p2_r6]

@[norm_projection] def tax_norm_art60_p2_r6Projection : LegalModel.EnumerationProjection tax_norm_art60_p2_r6Model :=
  { relation := .penalty
    prerequisites := ["纳税人不办理税务登记"]
    actor := "纳税人"
    proceduralTiming := some "逾期不改正"
    decode := tax_norm_art60_p2_r6Mapping.decodeExact "由税务机关责令限期改正；逾期不改正的，经税务机关提请，由工商行政管理机关吊销其营业执照" "纳税人不办理税务登记的，由税务机关责令限期改正；逾期不改正的，经税务机关提请，由工商行政管理机关吊销其营业执照。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art60_p3_r7Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 60, "3"⟩, quotation := "纳税人未按照规定使用税务登记证件，或者转借、涂改、损毁、买卖、伪造税务登记证件的，处二千元以上一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款。" } "实际记录：处二千元以上一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art60_p3_r7]

@[legal_model] def tax_norm_art60_p3_r7Mapping : LegalModel.EnumerationMapping tax_norm_art60_p3_r7Model :=
  tax_norm_art60_p3_r7Model.mapSingleExplicit "纳税人未按照规定使用税务登记证件，或者转借、涂改、损毁、买卖、伪造税务登记证件的，处二千元以上一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款。" [.tax_norm_art60_p3_r7]

@[norm_projection] def tax_norm_art60_p3_r7Projection : LegalModel.EnumerationProjection tax_norm_art60_p3_r7Model :=
  { relation := .penalty
    prerequisites := ["未按照规定使用税务登记证件，或者转借、涂改、损毁、买卖、伪造税务登记证件"]
    actor := "纳税人"
    quantityConstraint := some "二千元以上一万元以下；一万元以上五万元以下"
    decode := tax_norm_art60_p3_r7Mapping.decodeExact "处二千元以上一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款" "纳税人未按照规定使用税务登记证件，或者转借、涂改、损毁、买卖、伪造税务登记证件的，处二千元以上一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art62_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 62, "1"⟩, quotation := "纳税人未按照规定的期限办理纳税申报和报送纳税资料的，或者扣缴义务人未按照规定的期限向税务机关报送代扣代缴、代收代缴税款报告表和有关资料的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，可以处二千元以上一万元以下的罚款。" } "实际记录：未按期办理纳税申报和报送纳税资料，或未按期报送代扣代缴、代收代缴税款报告表及有关资料，由税务机关责令限期改正并处罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art62_p1_r0]

@[legal_model] def tax_norm_art62_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art62_p1_r0Model :=
  tax_norm_art62_p1_r0Model.mapSingleExplicit "纳税人未按照规定的期限办理纳税申报和报送纳税资料的，或者扣缴义务人未按照规定的期限向税务机关报送代扣代缴、代收代缴税款报告表和有关资料的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，可以处二千元以上一万元以下的罚款。" [.tax_norm_art62_p1_r0]

@[norm_projection] def tax_norm_art62_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art62_p1_r0Model :=
  { relation := .penalty
    prerequisites := ["纳税人未按照规定的期限办理纳税申报和报送纳税资料", "扣缴义务人未按照规定的期限向税务机关报送代扣代缴、代收代缴税款报告表和有关资料"]
    actor := "纳税人、扣缴义务人"
    quantityConstraint := some "二千元以下；情节严重的，二千元以上一万元以下"
    decode := tax_norm_art62_p1_r0Mapping.decodeExact "未按期办理纳税申报和报送纳税资料，或未按期报送代扣代缴、代收代缴税款报告表及有关资料，由税务机关责令限期改正并处罚款" "纳税人未按照规定的期限办理纳税申报和报送纳税资料的，或者扣缴义务人未按照规定的期限向税务机关报送代扣代缴、代收代缴税款报告表和有关资料的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，可以处二千元以上一万元以下的罚款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art63_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 63, "1"⟩, quotation := "纳税人伪造、变造、隐匿、擅自销毁帐簿、记帐凭证，或者在帐簿上多列支出或者不列、少列收入，或者经税务机关通知申报而拒不申报或者进行虚假的纳税申报，不缴或者少缴应纳税款的，是偷税。" } "实际记录：偷税是指纳税人伪造、变造、隐匿、擅自销毁帐簿、记帐凭证，或在帐簿上多列支出或不列、少列收入，或经通知申报而拒不申报或进行虚假纳税申报，不缴或少缴应纳税款的行为" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art63_p1_r0]

@[legal_model] def tax_norm_art63_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art63_p1_r0Model :=
  tax_norm_art63_p1_r0Model.mapSingleExplicit "纳税人伪造、变造、隐匿、擅自销毁帐簿、记帐凭证，或者在帐簿上多列支出或者不列、少列收入，或者经税务机关通知申报而拒不申报或者进行虚假的纳税申报，不缴或者少缴应纳税款的，是偷税。" [.tax_norm_art63_p1_r0]

@[norm_projection] def tax_norm_art63_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art63_p1_r0Model :=
  { relation := .composition
    prerequisites := ["伪造、变造、隐匿、擅自销毁帐簿、记帐凭证", "在帐簿上多列支出或者不列、少列收入", "经税务机关通知申报而拒不申报或者进行虚假的纳税申报", "不缴或者少缴应纳税款"]
    actor := "纳税人"
    decode := tax_norm_art63_p1_r0Mapping.decodeExact "偷税是指纳税人伪造、变造、隐匿、擅自销毁帐簿、记帐凭证，或在帐簿上多列支出或不列、少列收入，或经通知申报而拒不申报或进行虚假纳税申报，不缴或少缴应纳税款的行为" "纳税人伪造、变造、隐匿、擅自销毁帐簿、记帐凭证，或者在帐簿上多列支出或者不列、少列收入，或者经税务机关通知申报而拒不申报或者进行虚假的纳税申报，不缴或者少缴应纳税款的，是偷税。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art63_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 63, "1"⟩, quotation := "对纳税人偷税的，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。" } "实际记录：对纳税人偷税的，追缴其不缴或者少缴的税款、滞纳金，并处罚款；构成犯罪的，依法追究刑事责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art63_p1_r1]

@[legal_model] def tax_norm_art63_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art63_p1_r1Model :=
  tax_norm_art63_p1_r1Model.mapSingleExplicit "对纳税人偷税的，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。" [.tax_norm_art63_p1_r1]

@[norm_projection] def tax_norm_art63_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art63_p1_r1Model :=
  { relation := .penalty
    prerequisites := ["纳税人偷税"]
    actor := "税务机关"
    quantityConstraint := some "不缴或者少缴的税款百分之五十以上五倍以下"
    decode := tax_norm_art63_p1_r1Mapping.decodeExact "对纳税人偷税的，追缴其不缴或者少缴的税款、滞纳金，并处罚款；构成犯罪的，依法追究刑事责任" "对纳税人偷税的，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art63_p2_r2Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 63, "2"⟩, quotation := "扣缴义务人采取前款所列手段，不缴或者少缴已扣、已收税款，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。" } "实际记录：扣缴义务人采取前款所列手段，不缴或者少缴已扣、已收税款的，追缴其不缴或者少缴的税款、滞纳金，并处罚款；构成犯罪的，依法追究刑事责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art63_p2_r2]

@[legal_model] def tax_norm_art63_p2_r2Mapping : LegalModel.EnumerationMapping tax_norm_art63_p2_r2Model :=
  tax_norm_art63_p2_r2Model.mapSingleExplicit "扣缴义务人采取前款所列手段，不缴或者少缴已扣、已收税款，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。" [.tax_norm_art63_p2_r2]

@[norm_projection] def tax_norm_art63_p2_r2Projection : LegalModel.EnumerationProjection tax_norm_art63_p2_r2Model :=
  { relation := .penalty
    prerequisites := ["扣缴义务人采取前款所列手段，不缴或者少缴已扣、已收税款"]
    actor := "税务机关"
    quantityConstraint := some "不缴或者少缴的税款百分之五十以上五倍以下"
    decode := tax_norm_art63_p2_r2Mapping.decodeExact "扣缴义务人采取前款所列手段，不缴或者少缴已扣、已收税款的，追缴其不缴或者少缴的税款、滞纳金，并处罚款；构成犯罪的，依法追究刑事责任" "扣缴义务人采取前款所列手段，不缴或者少缴已扣、已收税款，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art64_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 64, "1"⟩, quotation := "纳税人、扣缴义务人编造虚假计税依据的，由税务机关责令限期改正，并处五万元以下的罚款。" } "实际记录：纳税人、扣缴义务人编造虚假计税依据的，责令限期改正，并处罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art64_p1_r0]

@[legal_model] def tax_norm_art64_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art64_p1_r0Model :=
  tax_norm_art64_p1_r0Model.mapSingleExplicit "纳税人、扣缴义务人编造虚假计税依据的，由税务机关责令限期改正，并处五万元以下的罚款。" [.tax_norm_art64_p1_r0]

@[norm_projection] def tax_norm_art64_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art64_p1_r0Model :=
  { relation := .penalty
    prerequisites := ["纳税人、扣缴义务人编造虚假计税依据"]
    actor := "税务机关"
    quantityConstraint := some "五万元以下"
    decode := tax_norm_art64_p1_r0Mapping.decodeExact "纳税人、扣缴义务人编造虚假计税依据的，责令限期改正，并处罚款" "纳税人、扣缴义务人编造虚假计税依据的，由税务机关责令限期改正，并处五万元以下的罚款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art64_p2_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 64, "2"⟩, quotation := "纳税人不进行纳税申报，不缴或者少缴应纳税款的，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款。" } "实际记录：纳税人不进行纳税申报，不缴或者少缴应纳税款的，追缴其不缴或者少缴的税款、滞纳金，并处罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art64_p2_r1]

@[legal_model] def tax_norm_art64_p2_r1Mapping : LegalModel.EnumerationMapping tax_norm_art64_p2_r1Model :=
  tax_norm_art64_p2_r1Model.mapSingleExplicit "纳税人不进行纳税申报，不缴或者少缴应纳税款的，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款。" [.tax_norm_art64_p2_r1]

@[norm_projection] def tax_norm_art64_p2_r1Projection : LegalModel.EnumerationProjection tax_norm_art64_p2_r1Model :=
  { relation := .penalty
    prerequisites := ["纳税人不进行纳税申报，不缴或者少缴应纳税款"]
    actor := "税务机关"
    quantityConstraint := some "不缴或者少缴的税款百分之五十以上五倍以下"
    decode := tax_norm_art64_p2_r1Mapping.decodeExact "纳税人不进行纳税申报，不缴或者少缴应纳税款的，追缴其不缴或者少缴的税款、滞纳金，并处罚款" "纳税人不进行纳税申报，不缴或者少缴应纳税款的，由税务机关追缴其不缴或者少缴的税款、滞纳金，并处不缴或者少缴的税款百分之五十以上五倍以下的罚款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art65_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 65, "1"⟩, quotation := "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，妨碍税务机关追缴欠缴的税款的，由税务机关追缴欠缴的税款、滞纳金，并处欠缴税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。" } "实际记录：纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，妨碍税务机关追缴欠缴的税款的，追缴欠缴的税款、滞纳金，并处罚款；构成犯罪的，依法追究刑事责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art65_p1_r0]

@[legal_model] def tax_norm_art65_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art65_p1_r0Model :=
  tax_norm_art65_p1_r0Model.mapSingleExplicit "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，妨碍税务机关追缴欠缴的税款的，由税务机关追缴欠缴的税款、滞纳金，并处欠缴税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。" [.tax_norm_art65_p1_r0]

@[norm_projection] def tax_norm_art65_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art65_p1_r0Model :=
  { relation := .penalty
    prerequisites := ["纳税人欠缴应纳税款", "采取转移或者隐匿财产的手段，妨碍税务机关追缴欠缴的税款"]
    actor := "税务机关"
    quantityConstraint := some "欠缴税款百分之五十以上五倍以下"
    decode := tax_norm_art65_p1_r0Mapping.decodeExact "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，妨碍税务机关追缴欠缴的税款的，追缴欠缴的税款、滞纳金，并处罚款；构成犯罪的，依法追究刑事责任" "纳税人欠缴应纳税款，采取转移或者隐匿财产的手段，妨碍税务机关追缴欠缴的税款的，由税务机关追缴欠缴的税款、滞纳金，并处欠缴税款百分之五十以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art66_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 66, "1"⟩, quotation := "以假报出口或者其他欺骗手段，骗取国家出口退税款的，由税务机关追缴其骗取的退税款，并处骗取税款一倍以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。" } "实际记录：以假报出口或者其他欺骗手段，骗取国家出口退税款的，追缴其骗取的退税款，并处罚款；构成犯罪的，依法追究刑事责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art66_p1_r0]

@[legal_model] def tax_norm_art66_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art66_p1_r0Model :=
  tax_norm_art66_p1_r0Model.mapSingleExplicit "以假报出口或者其他欺骗手段，骗取国家出口退税款的，由税务机关追缴其骗取的退税款，并处骗取税款一倍以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。" [.tax_norm_art66_p1_r0]

@[norm_projection] def tax_norm_art66_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art66_p1_r0Model :=
  { relation := .penalty
    prerequisites := ["以假报出口或者其他欺骗手段，骗取国家出口退税款"]
    actor := "税务机关"
    quantityConstraint := some "骗取税款一倍以上五倍以下"
    decode := tax_norm_art66_p1_r0Mapping.decodeExact "以假报出口或者其他欺骗手段，骗取国家出口退税款的，追缴其骗取的退税款，并处罚款；构成犯罪的，依法追究刑事责任" "以假报出口或者其他欺骗手段，骗取国家出口退税款的，由税务机关追缴其骗取的退税款，并处骗取税款一倍以上五倍以下的罚款；构成犯罪的，依法追究刑事责任。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art66_p2_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 66, "2"⟩, quotation := "对骗取国家出口退税款的，税务机关可以在规定期间内停止为其办理出口退税。" } "实际记录：对骗取国家出口退税款的，可以在规定期间内停止为其办理出口退税" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art66_p2_r1]

@[legal_model] def tax_norm_art66_p2_r1Mapping : LegalModel.EnumerationMapping tax_norm_art66_p2_r1Model :=
  tax_norm_art66_p2_r1Model.mapSingleExplicit "对骗取国家出口退税款的，税务机关可以在规定期间内停止为其办理出口退税。" [.tax_norm_art66_p2_r1]

@[norm_projection] def tax_norm_art66_p2_r1Projection : LegalModel.EnumerationProjection tax_norm_art66_p2_r1Model :=
  { relation := .authority
    prerequisites := ["骗取国家出口退税款"]
    actor := "税务机关"
    proceduralTiming := some "规定期间内"
    decode := tax_norm_art66_p2_r1Mapping.decodeExact "对骗取国家出口退税款的，可以在规定期间内停止为其办理出口退税" "对骗取国家出口退税款的，税务机关可以在规定期间内停止为其办理出口退税。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art67_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 67, "1"⟩, quotation := "以暴力、威胁方法拒不缴纳税款的，是抗税" } "实际记录：抗税是指以暴力、威胁方法拒不缴纳税款的行为" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art67_p1_r0]

@[legal_model] def tax_norm_art67_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art67_p1_r0Model :=
  tax_norm_art67_p1_r0Model.mapSingleExplicit "以暴力、威胁方法拒不缴纳税款的，是抗税" [.tax_norm_art67_p1_r0]

@[norm_projection] def tax_norm_art67_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art67_p1_r0Model :=
  { relation := .composition
    prerequisites := ["以暴力、威胁方法拒不缴纳税款"]
    actor := "纳税人"
    decode := tax_norm_art67_p1_r0Mapping.decodeExact "抗税是指以暴力、威胁方法拒不缴纳税款的行为" "以暴力、威胁方法拒不缴纳税款的，是抗税"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art67_p1_r1Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 67, "1"⟩, quotation := "除由税务机关追缴其拒缴的税款、滞纳金外，依法追究刑事责任。情节轻微，未构成犯罪的，由税务机关追缴其拒缴的税款、滞纳金，并处拒缴税款一倍以上五倍以下的罚款。" } "实际记录：以暴力、威胁方法拒不缴纳税款的，除追缴其拒缴的税款、滞纳金外，依法追究刑事责任；情节轻微，未构成犯罪的，追缴其拒缴的税款、滞纳金，并处罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art67_p1_r1]

@[legal_model] def tax_norm_art67_p1_r1Mapping : LegalModel.EnumerationMapping tax_norm_art67_p1_r1Model :=
  tax_norm_art67_p1_r1Model.mapSingleExplicit "除由税务机关追缴其拒缴的税款、滞纳金外，依法追究刑事责任。情节轻微，未构成犯罪的，由税务机关追缴其拒缴的税款、滞纳金，并处拒缴税款一倍以上五倍以下的罚款。" [.tax_norm_art67_p1_r1]

@[norm_projection] def tax_norm_art67_p1_r1Projection : LegalModel.EnumerationProjection tax_norm_art67_p1_r1Model :=
  { relation := .penalty
    prerequisites := ["以暴力、威胁方法拒不缴纳税款"]
    exceptions := ["情节轻微，未构成犯罪"]
    actor := "税务机关"
    quantityConstraint := some "拒缴税款一倍以上五倍以下"
    decode := tax_norm_art67_p1_r1Mapping.decodeExact "以暴力、威胁方法拒不缴纳税款的，除追缴其拒缴的税款、滞纳金外，依法追究刑事责任；情节轻微，未构成犯罪的，追缴其拒缴的税款、滞纳金，并处罚款" "除由税务机关追缴其拒缴的税款、滞纳金外，依法追究刑事责任。情节轻微，未构成犯罪的，由税务机关追缴其拒缴的税款、滞纳金，并处拒缴税款一倍以上五倍以下的罚款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art68_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 68, "1"⟩, quotation := "纳税人、扣缴义务人在规定期限内不缴或者少缴应纳或者应解缴的税款，经税务机关责令限期缴纳，逾期仍未缴纳的，税务机关除依照本法第四十条的规定采取强制执行措施追缴其不缴或者少缴的税款外，可以处不缴或者少缴的税款百分之五十以上五倍以下的罚款。" } "实际记录：纳税人、扣缴义务人在规定期限内不缴或者少缴应纳或者应解缴的税款，经责令限期缴纳逾期仍未缴纳的，除依照本法第四十条的规定采取强制执行措施追缴外，可以处罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art68_p1_r0]

@[legal_model] def tax_norm_art68_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art68_p1_r0Model :=
  tax_norm_art68_p1_r0Model.mapSingleExplicit "纳税人、扣缴义务人在规定期限内不缴或者少缴应纳或者应解缴的税款，经税务机关责令限期缴纳，逾期仍未缴纳的，税务机关除依照本法第四十条的规定采取强制执行措施追缴其不缴或者少缴的税款外，可以处不缴或者少缴的税款百分之五十以上五倍以下的罚款。" [.tax_norm_art68_p1_r0]

@[norm_projection] def tax_norm_art68_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art68_p1_r0Model :=
  { relation := .penalty
    prerequisites := ["纳税人、扣缴义务人在规定期限内不缴或者少缴应纳或者应解缴的税款", "经税务机关责令限期缴纳，逾期仍未缴纳"]
    actor := "税务机关"
    proceduralTiming := some "规定期限内"
    quantityConstraint := some "不缴或者少缴的税款百分之五十以上五倍以下"
    decode := tax_norm_art68_p1_r0Mapping.decodeExact "纳税人、扣缴义务人在规定期限内不缴或者少缴应纳或者应解缴的税款，经责令限期缴纳逾期仍未缴纳的，除依照本法第四十条的规定采取强制执行措施追缴外，可以处罚款" "纳税人、扣缴义务人在规定期限内不缴或者少缴应纳或者应解缴的税款，经税务机关责令限期缴纳，逾期仍未缴纳的，税务机关除依照本法第四十条的规定采取强制执行措施追缴其不缴或者少缴的税款外，可以处不缴或者少缴的税款百分之五十以上五倍以下的罚款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art70_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 70, "1"⟩, quotation := "纳税人、扣缴义务人逃避、拒绝或者以其他方式阻挠税务机关检查的，由税务机关责令改正，可以处一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款。" } "实际记录：纳税人、扣缴义务人逃避、拒绝或者以其他方式阻挠税务机关检查的，责令改正，可以处罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art70_p1_r0]

@[legal_model] def tax_norm_art70_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art70_p1_r0Model :=
  tax_norm_art70_p1_r0Model.mapSingleExplicit "纳税人、扣缴义务人逃避、拒绝或者以其他方式阻挠税务机关检查的，由税务机关责令改正，可以处一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款。" [.tax_norm_art70_p1_r0]

@[norm_projection] def tax_norm_art70_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art70_p1_r0Model :=
  { relation := .penalty
    prerequisites := ["纳税人、扣缴义务人逃避、拒绝或者以其他方式阻挠税务机关检查"]
    actor := "税务机关"
    quantityConstraint := some "一万元以下；情节严重的，一万元以上五万元以下"
    decode := tax_norm_art70_p1_r0Mapping.decodeExact "纳税人、扣缴义务人逃避、拒绝或者以其他方式阻挠税务机关检查的，责令改正，可以处罚款" "纳税人、扣缴义务人逃避、拒绝或者以其他方式阻挠税务机关检查的，由税务机关责令改正，可以处一万元以下的罚款；情节严重的，处一万元以上五万元以下的罚款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art73_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 73, "1"⟩, quotation := "由税务机关处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一千元以上一万元以下的罚款。" } "实际记录：对开户银行或其他金融机构处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一千元以上一万元以下的罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art73_p1_r0]

@[legal_model] def tax_norm_art73_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art73_p1_r0Model :=
  tax_norm_art73_p1_r0Model.mapSingleExplicit "由税务机关处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一千元以上一万元以下的罚款。" [.tax_norm_art73_p1_r0]

@[norm_projection] def tax_norm_art73_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art73_p1_r0Model :=
  { relation := .penalty
    prerequisites := ["纳税人、扣缴义务人的开户银行或者其他金融机构拒绝接受税务机关依法检查纳税人、扣缴义务人存款帐户", "或者拒绝执行税务机关作出的冻结存款或者扣缴税款的决定", "或者在接到税务机关的书面通知后帮助纳税人、扣缴义务人转移存款", "造成税款流失"]
    actor := "税务机关"
    quantityConstraint := some "十万元以上五十万元以下；一千元以上一万元以下"
    decode := tax_norm_art73_p1_r0Mapping.decodeExact "对开户银行或其他金融机构处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一千元以上一万元以下的罚款" "由税务机关处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一千元以上一万元以下的罚款。"
    auditModelOmissions := true }

@[legal_model] def tax_norm_art86_p1_r0Model : LegalModel (List TaxNormRecord) :=
  .literal { provision := ⟨.registered "cn_05_012", "2015-04-24", 86, "1"⟩, quotation := "违反税收法律、行政法规应当给予行政处罚的行为，在五年内未被发现的，不再给予行政处罚。" } "实际记录：不再给予行政处罚" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.tax_norm_art86_p1_r0]

@[legal_model] def tax_norm_art86_p1_r0Mapping : LegalModel.EnumerationMapping tax_norm_art86_p1_r0Model :=
  tax_norm_art86_p1_r0Model.mapSingleExplicit "违反税收法律、行政法规应当给予行政处罚的行为，在五年内未被发现的，不再给予行政处罚。" [.tax_norm_art86_p1_r0]

@[norm_projection] def tax_norm_art86_p1_r0Projection : LegalModel.EnumerationProjection tax_norm_art86_p1_r0Model :=
  { relation := .exemption
    prerequisites := ["违反税收法律、行政法规应当给予行政处罚的行为在五年内未被发现"]
    actor := "税务机关"
    proceduralTiming := some "五年内"
    decode := tax_norm_art86_p1_r0Mapping.decodeExact "不再给予行政处罚" "违反税收法律、行政法规应当给予行政处罚的行为，在五年内未被发现的，不再给予行政处罚。"
    auditModelOmissions := true }


@[legal_model] def art54p1FullTextCoverageModel : LegalModel (List TaxNormRecord) :=
  .literal art54p1 "原文全文覆盖：第54条第1款及印刷分项。" "仅登记上游 Norm 快照未抽取的印刷分项文本覆盖，不新增 Norm 记录或法律结论。" [.tax_norm_art54_p1_r1]

@[legal_model] def art54p1FullTextCoverageMapping : LegalModel.EnumerationMapping art54p1FullTextCoverageModel :=
  art54p1FullTextCoverageModel.mapSingleExplicit "税务机关有权进行下列税务检查：\n（一）检查纳税人的帐簿、记帐凭证、报表和有关资料，检查扣缴义务人代扣代缴、代收代缴税款帐簿、记帐凭证和有关资料；\n（二）到纳税人的生产、经营场所和货物存放地检查纳税人应纳税的商品、货物或者其他财产，检查扣缴义务人与代扣代缴、代收代缴税款有关的经营情况；\n（三）责成纳税人、扣缴义务人提供与纳税或者代扣代缴、代收代缴税款有关的文件、证明材料和有关资料；\n（四）询问纳税人、扣缴义务人与纳税或者代扣代缴、代收代缴税款有关的问题和情况；\n（五）到车站、码头、机场、邮政企业及其分支机构检查纳税人托运、邮寄应纳税商品、货物或者其他财产的有关单据、凭证和有关资料；\n（六）经县以上税务局（分局）局长批准，凭全国统一格式的检查存款帐户许可证明，查询从事生产、经营的纳税人、扣缴义务人在银行或者其他金融机构的存款帐户。税务机关在调查税收违法案件时，经设区的市、自治州以上税务局（分局）局长批准，可以查询案件涉嫌人员的储蓄存款。税务机关查询所获得的资料，不得用于税收以外的用途。" [.tax_norm_art54_p1_r1]

@[legal_model] def art60p1FullTextCoverageModel : LegalModel (List TaxNormRecord) :=
  .literal art60p1 "原文全文覆盖：第60条第1款及印刷分项。" "仅登记上游 Norm 快照未抽取的印刷分项文本覆盖，不新增 Norm 记录或法律结论。" [.tax_norm_art60_p1_r1]

@[legal_model] def art60p1FullTextCoverageMapping : LegalModel.EnumerationMapping art60p1FullTextCoverageModel :=
  art60p1FullTextCoverageModel.mapSingleExplicit "纳税人有下列行为之一的，由税务机关责令限期改正，可以处二千元以下的罚款；情节严重的，处二千元以上一万元以下的罚款：\n（一）未按照规定的期限申报办理税务登记、变更或者注销登记的；\n（二）未按照规定设置、保管帐簿或者保管记帐凭证和有关资料的；\n（三）未按照规定将财务、会计制度或者财务、会计处理办法和会计核算软件报送税务机关备查的；\n（四）未按照规定将其全部银行帐号向税务机关报告的；\n（五）未按照规定安装、使用税控装置，或者损毁或者擅自改动税控装置的。" [.tax_norm_art60_p1_r1]

@[legal_model] def art73p1FullTextCoverageModel : LegalModel (List TaxNormRecord) :=
  .literal art73p1 "原文全文覆盖：第73条完整段落。" "仅登记上游 Norm 快照未抽取部分的全文词项覆盖，不新增 Norm 记录或法律结论。" [.tax_norm_art73_p1_r0]

@[legal_model] def art73p1FullTextCoverageMapping : LegalModel.EnumerationMapping art73p1FullTextCoverageModel :=
  art73p1FullTextCoverageModel.mapSingleExplicit "纳税人、扣缴义务人的开户银行或者其他金融机构拒绝接受税务机关依法检查纳税人、扣缴义务人存款帐户，或者拒绝执行税务机关作出的冻结存款或者扣缴税款的决定，或者在接到税务机关的书面通知后帮助纳税人、扣缴义务人转移存款，造成税款流失的，由税务机关处十万元以上五十万元以下的罚款，对直接负责的主管人员和其他直接责任人员处一千元以上一万元以下的罚款。" [.tax_norm_art73_p1_r0]

@[legal_auxiliary "核对全部法源锚点的条号位置，不构成新的法律判断"]
theorem all_source_article_positions_match :
      art37p1.provision.article = .ordinary 37 ∧
      art42p1.provision.article = .ordinary 42 ∧
      art43p1.provision.article = .ordinary 43 ∧
      art44p1.provision.article = .ordinary 44 ∧
      art45p1.provision.article = .ordinary 45 ∧
      art45p2.provision.article = .ordinary 45 ∧
      art45p3.provision.article = .ordinary 45 ∧
      art48p1.provision.article = .ordinary 48 ∧
      art54p1.provision.article = .ordinary 54 ∧
      art59p1.provision.article = .ordinary 59 ∧
      art60p1.provision.article = .ordinary 60 ∧
      art60p2.provision.article = .ordinary 60 ∧
      art60p3.provision.article = .ordinary 60 ∧
      art62p1.provision.article = .ordinary 62 ∧
      art63p1.provision.article = .ordinary 63 ∧
      art63p2.provision.article = .ordinary 63 ∧
      art64p1.provision.article = .ordinary 64 ∧
      art64p2.provision.article = .ordinary 64 ∧
      art65p1.provision.article = .ordinary 65 ∧
      art66p1.provision.article = .ordinary 66 ∧
      art66p2.provision.article = .ordinary 66 ∧
      art67p1.provision.article = .ordinary 67 ∧
      art68p1.provision.article = .ordinary 68 ∧
      art70p1.provision.article = .ordinary 70 ∧
      art73p1.provision.article = .ordinary 73 ∧
      art86p1.provision.article = .ordinary 86 := by
  decide

end CnLaw.Semantics.Economic.Taxation
