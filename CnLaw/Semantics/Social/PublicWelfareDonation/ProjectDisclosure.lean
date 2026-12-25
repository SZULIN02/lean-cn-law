import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 公益事业捐赠法工程建设、竣工通报与受赠公开
《中华人民共和国公益事业捐赠法》1999-06-28通过，1999-09-01施行（权威版别键 `1999-06-28`）。第13、19、20、22条。
https://pjzx.mof.gov.cn/zhengceguiding/201212/t20121225_720768.htm
-/

namespace CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure
open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Semantics.Constitution.LocalOrgans

@[legal_auxiliary "三值析取成立当且仅当至少一个分支有肯定证据"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] structure Project where
  agreement : FactStatus
  fundingTerms : FactStatus
  constructionTerms : FactStatus
  managementTerms : FactStatus
  useTerms : FactStatus
  approvalProcedure : FactStatus
  organizedByRecipient : FactStatus
  organizedJointly : FactStatus
  qualityMeetsStandard : FactStatus

/-- 签约内容与建设环节分别查验。审批手续和施工组织方式不相互替代。 -/
@[legal_model] structure ProjectCheck where
  contract : FactStatus
  execution : FactStatus

@[legal_model] def projectCheck : LegalModel (Project → ProjectCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-06-28", .ordinary 13, "1"⟩,
        "捐赠人捐赠财产兴建公益事业工程项目，应当与受赠人订立捐赠协议，对工程项目的资金、建设、管理和使用作出约定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_014", "1999-06-28", .ordinary 13, "2"⟩,
        "捐赠的公益事业工程项目由受赠单位按照国家有关规定办理项目审批手续，并组织施工或者由受赠人和捐赠人共同组织施工。工程质量应当符合国家质量标准。"⟩, .relatedProvision, "审批手续、施工组织方式和国家质量标准。"⟩]
     conclusion := "捐建工程必须订立协议且约定四项内容。建设环节核受赠单位办理审批、单独或与捐赠人共同组织施工及工程质量。"
     scopeNote := "限捐赠财产兴建公益事业工程项目。建设环节按已施工项目核验，不从缺项推断协议无效。"
     externalFacts := ["协议及资金、建设、管理、使用条款是否具备。",
       "受赠单位是否按规定办理项目审批手续，施工组织方式和工程质量是否符合要求。"] },
   fun p =>
     ⟨p.agreement.and (p.fundingTerms.and
       (p.constructionTerms.and (p.managementTerms.and p.useTerms))),
      p.approvalProcedure.and
        ((p.organizedByRecipient.or p.organizedJointly).and p.qualityMeetsStandard)⟩⟩

theorem contract_iff (p : Project) :
    (projectCheck.expected p).contract = .established ↔
      p.agreement = .established ∧ p.fundingTerms = .established ∧
      p.constructionTerms = .established ∧ p.managementTerms = .established ∧
      p.useTerms = .established := by
  simp only [projectCheck, FactStatus.and_eq_established_iff]

theorem execution_iff (p : Project) :
    (projectCheck.expected p).execution = .established ↔
      p.approvalProcedure = .established ∧
      (p.organizedByRecipient = .established ∨ p.organizedJointly = .established) ∧
      p.qualityMeetsStandard = .established := by
  simp only [projectCheck, FactStatus.and_eq_established_iff, either]

theorem missing_use_terms (p : Project) :
    (projectCheck.expected { p with agreement := .established, useTerms := .negated }).contract =
      .negated := by
  cases p with
  | mk a f c m u b r j q => cases f <;> cases c <;> cases m <;> rfl

theorem joint_organization (p : Project) :
    (projectCheck.expected { p with organizedByRecipient := .negated, organizedJointly := .established }).execution =
      p.approvalProcedure.and p.qualityMeetsStandard := by
  change p.approvalProcedure.and (FactStatus.established.and p.qualityMeetsStandard) = _
  rw [FactStatus.established_and]

theorem donor_alone (p : Project) :
    (projectCheck.expected { p with organizedByRecipient := .negated, organizedJointly := .negated }).execution = .negated := by
  cases p with
  | mk a f c m u b r j q => cases b <;> rfl

/-- 分别记录工程建设、建设资金使用和工程质量验收情况是否向捐赠人通报。 -/
@[legal_model] structure Notice where
  construction : FactStatus
  spending : FactStatus
  acceptance : FactStatus

@[legal_model] def completionGap : LegalModel (FactStatus → Notice → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-06-28", .ordinary 13, "3"⟩,
        "捐赠的公益事业工程项目竣工后，受赠单位应当将工程建设、建设资金的使用和工程质量验收情况向捐赠人通报。"⟩
     methods := [.literal]
     conclusion := "项目竣工后受赠单位应向捐赠人通报三项情况，缺少任何一项均有缺口。"
     scopeNote := "只在竣工后检查该项通报，不设原文未载的天数。观察时点缺项不直接认定违法迟延。"
     externalFacts := ["是否竣工，三项情况是否分别向捐赠人通报。"] },
   fun completed n => completed.and (n.construction.and (n.spending.and n.acceptance)).not⟩

@[legal_auxiliary "并列的通报项目中任一缺失即可否定完整性"]
private theorem incomplete (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem notice_gap_iff (d : FactStatus) (n : Notice) :
    completionGap.expected d n = .established ↔
      d = .established ∧ (n.construction = .negated ∨ n.spending = .negated ∨
        n.acceptance = .negated) := by
  have absent (a : FactStatus) : a.not = .established ↔ a = .negated := by
    cases a <;> decide
  simp only [completionGap, FactStatus.and_eq_established_iff, absent, incomplete]

theorem missing_acceptance (d : FactStatus) :
    completionGap.expected d ⟨.established, .established, .negated⟩ = d :=
  FactStatus.and_established d

@[legal_model] def governance :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-06-28", .ordinary 19, "1"⟩,
        "受赠人应当依照国家有关规定，建立健全财务会计制度和受赠财产的使用制度，加强对受赠财产的管理。"⟩
     methods := [.literal]
     conclusion := "财务会计制度和受赠财产使用制度均须建立健全。"
     scopeNote := "只核两项制度建设，不由制度齐备推断具体财产管理充分。"
     externalFacts := ["两项制度是否依照国家有关规定建立健全。"] },
   fun accounts useRules => accounts.and useRules⟩

theorem governance_iff (a u : FactStatus) :
    governance.expected a u = .established ↔
      a = .established ∧ u = .established :=
  FactStatus.and_eq_established_iff a u

@[legal_model] structure Oversight where
  annualReport : FactStatus
  auditPower : FactStatus

@[legal_model] def oversight :
    LegalModel (FactStatus → FactStatus → FactStatus → Oversight) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-06-28", .ordinary 20, "1"⟩,
        "受赠人每年度应当向政府有关部门报告受赠财产的使用、管理情况，接受监督。必要时，政府有关部门可以对其财务进行审计。"⟩
     methods := [.literal]
     conclusion := "年度报告应向政府有关部门说明使用和管理两方面情况。必要时该部门可以开展财务审计。"
     scopeNote := "核同一年度报告内容和审计权限条件。报告缺项不自动认定审计必要，必要也不表示已审计。"
     externalFacts := ["受赠人是否已向政府有关部门报告当年使用、管理情况，财务审计是否必要。"] },
   fun useReport managementReport necessary =>
     ⟨useReport.and managementReport, necessary⟩⟩

theorem annual_report_iff (u m a : FactStatus) :
    (oversight.expected u m a).annualReport = .established ↔
      u = .established ∧ m = .established :=
  FactStatus.and_eq_established_iff u m

theorem audit_independence :
    (oversight.expected .established .negated .undetermined).annualReport = .negated ∧
    (oversight.expected .established .negated .undetermined).auditPower = .undetermined ∧
    (oversight.expected .established .established .established).annualReport = .established ∧
    (oversight.expected .established .established .established).auditPower = .established :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def disclosure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-06-28", .ordinary 22, "1"⟩,
        "受赠人应当公开接受捐赠的情况和受赠财产的使用、管理情况，接受社会监督。"⟩
     methods := [.literal]
     conclusion := "须向社会公开接受捐赠、使用和管理情况。"
     scopeNote := "只核公开范围。向捐赠人通报、向政府有关部门报告不能直接充当公开事实。"
     externalFacts := ["受赠人是否已分别向社会公开接受捐赠、受赠财产使用及管理情况。"] },
   fun receipt usage management => receipt.and (usage.and management)⟩

theorem disclosure_iff (r u m : FactStatus) :
    disclosure.expected r u m = .established ↔
      r = .established ∧ u = .established ∧ m = .established := by
  simp only [disclosure, FactStatus.and_eq_established_iff]

theorem separate_audiences (r a : FactStatus) :
    completionGap.expected .established ⟨.established, .established, .established⟩ = .negated ∧
    (oversight.expected .established .established a).annualReport = .established ∧
    disclosure.expected r .established .established = r :=
  ⟨rfl, rfl, FactStatus.and_established r⟩

theorem publication_alone (a : FactStatus) :
    disclosure.expected .established .established .established = .established ∧
    (oversight.expected .negated .established a).annualReport = .negated ∧
    completionGap.expected .established ⟨.established, .negated, .established⟩ = .established :=
  ⟨rfl, rfl, rfl⟩

/-! ## 第20条第2款、第3款补齐建模：海关监督与侨务部门参与监督 -/

/-- 第20条第2款核验输入：海关对减免关税捐赠物品依法实施监督管理。 -/
@[legal_model] structure Art20CustomsCase where
  isDonatedItem : FactStatus
  tariffReducedOrExempt : FactStatus
  isCustomsAuthority : FactStatus
  actsLawfully : FactStatus
  deriving DecidableEq, Repr

/-- 第20条第2款核验结果：标的落入海关减免税捐赠物品监管范围与依法监管合规性。 -/
@[legal_model] structure Art20CustomsOutcome where
  subjectToCustomsSupervision : FactStatus
  lawfulSupervision : FactStatus
  deriving DecidableEq, Repr

/-- 第20条第2款：海关对减免关税的捐赠物品依法实施监督和管理。 -/
@[legal_model] def customsSupervision : LegalModel (Art20CustomsCase → Art20CustomsOutcome) :=
  LegalModel.literal
    (oversight.reading.source.atPosition (.ordinary 20) "2"
      "海关对减免关税的捐赠物品依法实施监督和管理。")
    "标的须同时属捐赠物品且享受减免关税，始落入第20条第2款海关监管范围；实施监管还须由海关依法进行。"
    "非减免关税物品不落入本款特定监管范围，但不否定海关一般进出境监管职权。"
    (fun c =>
      let covered := c.isDonatedItem.and c.tariffReducedOrExempt
      ⟨covered, FactStatus.all [covered, c.isCustomsAuthority, c.actsLawfully]⟩)
    (externalFacts := ["是否属捐赠物品、是否减免关税、主体是否为海关及是否依法实施监督管理。"])

theorem customs_supervision_iff (c : Art20CustomsCase) :
    ((customsSupervision.expected c).subjectToCustomsSupervision = .established ↔
      c.isDonatedItem = .established ∧ c.tariffReducedOrExempt = .established) ∧
    ((customsSupervision.expected c).lawfulSupervision = .established ↔
      c.isDonatedItem = .established ∧ c.tariffReducedOrExempt = .established ∧
      c.isCustomsAuthority = .established ∧ c.actsLawfully = .established) := by
  cases c with
  | mk item tax auth law =>
    simp [customsSupervision, LegalModel.literal, FactStatus.and_eq_established_iff,
      FactStatus.all_eq_established_iff, and_assoc]

/-- 第20条第3款核验输入：县级以上人民政府侨务部门参与华侨向境内捐赠财产使用与管理监督。 -/
@[legal_model] structure Art20OverseasAffairsCase where
  isOverseasChineseDomesticDonation : FactStatus
  isOverseasAffairsDept : FactStatus
  govLevel : Option Level
  supervisesUse : FactStatus
  supervisesManagement : FactStatus
  deriving DecidableEq

/-- 第20条第3款：县级以上人民政府侨务部门可以参与对华侨向境内捐赠财产使用与管理的监督。 -/
@[legal_model] def overseasAffairsSupervision :
    LegalModel (Art20OverseasAffairsCase → FactStatus) :=
  LegalModel.literal
    (oversight.reading.source.atPosition (.ordinary 20) "3"
      "县级以上人民政府侨务部门可以参与对华侨向境内捐赠财产使用与管理的监督。")
    "华侨向境内捐赠的财产使用或管理监督，可由县级以上人民政府侨务部门参与；低于县级排除，层级不明保持未决。"
    "本款属许可参与监督权限，不替代第20条第1款政府有关部门年度报告接收与必要财务审计职责。"
    (fun c =>
      let levelOk := match c.govLevel with
        | some .county | some .aboveCounty => .established
        | some .belowCounty => .negated
        | none => .undetermined
      FactStatus.all
        [c.isOverseasChineseDomesticDonation, c.isOverseasAffairsDept, levelOk,
         c.supervisesUse.or c.supervisesManagement])
    (externalFacts := ["是否属华侨向境内捐赠财产、是否属侨务部门、政府层级以及监督对象为使用抑或管理。"])

theorem overseas_affairs_supervision_iff (c : Art20OverseasAffairsCase) :
    overseasAffairsSupervision.expected c = .established ↔
      c.isOverseasChineseDomesticDonation = .established ∧
      c.isOverseasAffairsDept = .established ∧
      (c.govLevel = some .county ∨ c.govLevel = some .aboveCounty) ∧
      (c.supervisesUse = .established ∨ c.supervisesManagement = .established) := by
  cases c with
  | mk oc dept lv use mgmt =>
    cases lv with
    | none => simp [overseasAffairsSupervision, LegalModel.literal, FactStatus.all_eq_established_iff]
    | some l =>
      cases l <;> simp [overseasAffairsSupervision, LegalModel.literal,
        FactStatus.all_eq_established_iff, either]

theorem overseas_affairs_county_boundary :
    overseasAffairsSupervision.expected ⟨.established, .established, some .belowCounty, .established, .negated⟩ = .negated ∧
    overseasAffairsSupervision.expected ⟨.established, .established, some .county, .established, .negated⟩ = .established ∧
    overseasAffairsSupervision.expected ⟨.established, .established, some .aboveCounty, .negated, .established⟩ = .established ∧
    overseasAffairsSupervision.expected ⟨.established, .established, none, .established, .established⟩ = .undetermined := by
  decide

/-! ## 逐条机器核验投影（第13、19、20、22条） -/

@[legal_model, legal_non_action] inductive ProjectDisclosureNormClause where
  | art13p1ProjectAgreement
  | art13p2ApprovalAndConstruction
  | art13p2QualityStandard
  | art13p3CompletionNotice
  | art19p1InternalSystems
  | art20p1AnnualReport
  | art20p1AuditPower
  | art20p2CustomsSupervision
  | art20p3OverseasAffairsSupervision
  | art22p1PublicDisclosure
  deriving DecidableEq, Repr

@[legal_model] def art13p1Model : LegalModel (List ProjectDisclosureNormClause) :=
  projectCheck.reading.source.literalModel
    "捐赠人捐建公益事业工程项目应当与受赠人订立捐赠协议并约定资金、建设、管理和使用。"
    "仅核对第13条第1款。"
    [.art13p1ProjectAgreement]

@[legal_model] def art13p1Mapping : EnumerationMapping art13p1Model :=
  art13p1Model.mapSingleExplicit
    "捐赠人捐赠财产兴建公益事业工程项目，应当与受赠人订立捐赠协议，对工程项目的资金、建设、管理和使用作出约定"
    [.art13p1ProjectAgreement]

@[norm_projection] def art13p1Projection : EnumerationProjection art13p1Model :=
  art13p1Mapping.statement .duty "捐赠人"
    (decode := art13p1Mapping.decodeExact
      "与受赠人订立捐赠协议，对工程项目的资金、建设、管理和使用作出约定"
      "捐赠人捐赠财产兴建公益事业工程项目，应当与受赠人订立捐赠协议，对工程项目的资金、建设、管理和使用作出约定")
    (prerequisites := ["捐赠人捐赠财产兴建公益事业工程项目"])

@[legal_model] def art13p2ApprovalModel : LegalModel (List ProjectDisclosureNormClause) :=
  (projectCheck.reading.source.atPosition (.ordinary 13) "2"
    "捐赠的公益事业工程项目由受赠单位按照国家有关规定办理项目审批手续，并组织施工或者由受赠人和捐赠人共同组织施工。").literalModel
    "捐赠工程项目由受赠单位办理审批手续并单独或与捐赠人共同组织施工。"
    "仅核对第13条第2款前句。"
    [.art13p2ApprovalAndConstruction]

@[legal_model] def art13p2ApprovalMapping : EnumerationMapping art13p2ApprovalModel :=
  art13p2ApprovalModel.mapSingleExplicit
    "捐赠的公益事业工程项目由受赠单位按照国家有关规定办理项目审批手续，并组织施工或者由受赠人和捐赠人共同组织施工"
    [.art13p2ApprovalAndConstruction]

@[norm_projection] def art13p2ApprovalProjection : EnumerationProjection art13p2ApprovalModel :=
  art13p2ApprovalMapping.statement .duty "受赠单位"
    (decode := art13p2ApprovalMapping.decodeExact
      "按照国家有关规定办理项目审批手续，并组织施工或者由受赠人和捐赠人共同组织施工"
      "捐赠的公益事业工程项目由受赠单位按照国家有关规定办理项目审批手续，并组织施工或者由受赠人和捐赠人共同组织施工")
    (prerequisites := ["捐赠的公益事业工程项目"])

@[legal_model] def art13p2QualityModel : LegalModel (List ProjectDisclosureNormClause) :=
  (projectCheck.reading.source.atPosition (.ordinary 13) "2"
    "工程质量应当符合国家质量标准。").literalModel
    "捐赠工程项目的工程质量应当符合国家质量标准。"
    "仅核对第13条第2款后句。"
    [.art13p2QualityStandard]

@[legal_model] def art13p2QualityMapping : EnumerationMapping art13p2QualityModel :=
  art13p2QualityModel.mapSingleExplicit
    "工程质量应当符合国家质量标准"
    [.art13p2QualityStandard]

@[norm_projection] def art13p2QualityProjection : EnumerationProjection art13p2QualityModel :=
  art13p2QualityMapping.statement .duty "受赠单位"
    (decode := art13p2QualityMapping.decodeExact
      "工程质量应当符合国家质量标准"
      "工程质量应当符合国家质量标准")
    (prerequisites := ["捐赠的公益事业工程项目"])

@[legal_model] def art13p3Model : LegalModel (List ProjectDisclosureNormClause) :=
  completionGap.reading.source.literalModel
    "捐赠工程项目竣工后，受赠单位应当向捐赠人通报工程建设、资金使用和质量验收情况。"
    "仅核对第13条第3款。"
    [.art13p3CompletionNotice]

@[legal_model] def art13p3Mapping : EnumerationMapping art13p3Model :=
  art13p3Model.mapSingleExplicit
    "捐赠的公益事业工程项目竣工后，受赠单位应当将工程建设、建设资金的使用和工程质量验收情况向捐赠人通报"
    [.art13p3CompletionNotice]

@[norm_projection] def art13p3Projection : EnumerationProjection art13p3Model :=
  art13p3Mapping.statement .duty "受赠单位"
    (decode := art13p3Mapping.decodeExact
      "将工程建设、建设资金的使用和工程质量验收情况向捐赠人通报"
      "捐赠的公益事业工程项目竣工后，受赠单位应当将工程建设、建设资金的使用和工程质量验收情况向捐赠人通报")
    (prerequisites := ["捐赠的公益事业工程项目竣工后"])
    (proceduralTiming := some "竣工后")

@[legal_model] def art19p1Model : LegalModel (List ProjectDisclosureNormClause) :=
  governance.reading.source.literalModel
    "受赠人应当依照国家有关规定建立健全财务会计制度和受赠财产使用制度并加强管理。"
    "仅核对第19条第1款。"
    [.art19p1InternalSystems]

@[legal_model] def art19p1Mapping : EnumerationMapping art19p1Model :=
  art19p1Model.mapSingleExplicit
    "受赠人应当依照国家有关规定，建立健全财务会计制度和受赠财产的使用制度，加强对受赠财产的管理"
    [.art19p1InternalSystems]

@[norm_projection] def art19p1Projection : EnumerationProjection art19p1Model :=
  art19p1Mapping.statement .duty "受赠人"
    (decode := art19p1Mapping.decodeExact
      "依照国家有关规定，建立健全财务会计制度和受赠财产的使用制度，加强对受赠财产的管理"
      "受赠人应当依照国家有关规定，建立健全财务会计制度和受赠财产的使用制度，加强对受赠财产的管理")

@[legal_model] def art20p1ReportModel : LegalModel (List ProjectDisclosureNormClause) :=
  (oversight.reading.source.atPosition (.ordinary 20) "1"
    "受赠人每年度应当向政府有关部门报告受赠财产的使用、管理情况，接受监督。").literalModel
    "受赠人每年度应当向政府有关部门报告受赠财产的使用、管理情况并接受监督。"
    "仅核对第20条第1款前句。"
    [.art20p1AnnualReport]

@[legal_model] def art20p1ReportMapping : EnumerationMapping art20p1ReportModel :=
  art20p1ReportModel.mapSingleExplicit
    "受赠人每年度应当向政府有关部门报告受赠财产的使用、管理情况，接受监督"
    [.art20p1AnnualReport]

@[norm_projection] def art20p1ReportProjection : EnumerationProjection art20p1ReportModel :=
  art20p1ReportMapping.statement .duty "受赠人"
    (decode := art20p1ReportMapping.decodeExact
      "每年度向政府有关部门报告受赠财产的使用、管理情况，接受监督"
      "受赠人每年度应当向政府有关部门报告受赠财产的使用、管理情况，接受监督")
    (proceduralTiming := some "每年度")

@[legal_model] def art20p1AuditModel : LegalModel (List ProjectDisclosureNormClause) :=
  (oversight.reading.source.atPosition (.ordinary 20) "1"
    "必要时，政府有关部门可以对其财务进行审计。").literalModel
    "必要时政府有关部门可以对受赠人财务进行审计。"
    "仅核对第20条第1款后句。"
    [.art20p1AuditPower]

@[legal_model] def art20p1AuditMapping : EnumerationMapping art20p1AuditModel :=
  art20p1AuditModel.mapSingleExplicit
    "必要时，政府有关部门可以对其财务进行审计"
    [.art20p1AuditPower]

@[norm_projection] def art20p1AuditProjection : EnumerationProjection art20p1AuditModel :=
  art20p1AuditMapping.statement .authority "政府有关部门"
    (decode := art20p1AuditMapping.decodeExact
      "可以对其财务进行审计"
      "必要时，政府有关部门可以对其财务进行审计")
    (prerequisites := ["必要时"])

@[legal_model] def art20p2Model : LegalModel (List ProjectDisclosureNormClause) :=
  customsSupervision.reading.source.literalModel
    "海关对减免关税的捐赠物品依法实施监督和管理。"
    "仅核对第20条第2款。"
    [.art20p2CustomsSupervision]

@[legal_model] def art20p2Mapping : EnumerationMapping art20p2Model :=
  art20p2Model.mapSingleExplicit
    "海关对减免关税的捐赠物品依法实施监督和管理"
    [.art20p2CustomsSupervision]

@[norm_projection] def art20p2Projection : EnumerationProjection art20p2Model :=
  art20p2Mapping.statement .authority "海关"
    (decode := art20p2Mapping.decodeExact
      "对减免关税的捐赠物品依法实施监督和管理"
      "海关对减免关税的捐赠物品依法实施监督和管理")

@[legal_model] def art20p3Model : LegalModel (List ProjectDisclosureNormClause) :=
  overseasAffairsSupervision.reading.source.literalModel
    "县级以上人民政府侨务部门可以参与对华侨向境内捐赠财产使用与管理的监督。"
    "仅核对第20条第3款。"
    [.art20p3OverseasAffairsSupervision]

@[legal_model] def art20p3Mapping : EnumerationMapping art20p3Model :=
  art20p3Model.mapSingleExplicit
    "县级以上人民政府侨务部门可以参与对华侨向境内捐赠财产使用与管理的监督"
    [.art20p3OverseasAffairsSupervision]

@[norm_projection] def art20p3Projection : EnumerationProjection art20p3Model :=
  art20p3Mapping.statement .permission "县级以上人民政府侨务部门"
    (decode := art20p3Mapping.decodeExact
      "可以参与对华侨向境内捐赠财产使用与管理的监督"
      "县级以上人民政府侨务部门可以参与对华侨向境内捐赠财产使用与管理的监督")

@[legal_model] def art22p1Model : LegalModel (List ProjectDisclosureNormClause) :=
  disclosure.reading.source.literalModel
    "受赠人应当公开接受捐赠的情况和受赠财产的使用、管理情况，接受社会监督。"
    "仅核对第22条第1款。"
    [.art22p1PublicDisclosure]

@[legal_model] def art22p1Mapping : EnumerationMapping art22p1Model :=
  art22p1Model.mapSingleExplicit
    "受赠人应当公开接受捐赠的情况和受赠财产的使用、管理情况，接受社会监督"
    [.art22p1PublicDisclosure]

@[norm_projection] def art22p1Projection : EnumerationProjection art22p1Model :=
  art22p1Mapping.statement .duty "受赠人"
    (decode := art22p1Mapping.decodeExact
      "公开接受捐赠的情况和受赠财产的使用、管理情况，接受社会监督"
      "受赠人应当公开接受捐赠的情况和受赠财产的使用、管理情况，接受社会监督")

end CnLaw.Semantics.Social.PublicWelfareDonation.ProjectDisclosure
