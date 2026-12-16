import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 数据安全法 · 数据处理者义务、交易中介、调取配合与政务数据

《中华人民共和国数据安全法》（`cn_05_061`，2021年6月10日通过，2021年9月1日起施行）第27、29、30、32–36、38–40条。

本专题把「一般处理义务」「重要数据处理者的加码义务」「数据交易中介与许可」
「公权力调取数据」「向外国司法或者执法机构提供数据」「政务数据安全」分开核验。
不评价个案中的技术措施是否充分、情节是否严重、许可如何申请，也不计算罚款。
-/
namespace CnLaw.Semantics.DataSecurity.Obligations
open CnLaw CnLaw.Organization

/-! ## 第27条：全流程管理制度与重要数据处理者的负责人 -/

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 27, "1"⟩
  quotation := "开展数据处理活动应当依照法律、法规的规定，建立健全全流程数据安全管理制度，组织开展数据安全教育培训，采取相应的技术措施和其他必要措施，保障数据安全。利用互联网等信息网络开展数据处理活动，应当在网络安全等级保护制度的基础上，履行上述数据安全保护义务。"

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 27, "2"⟩
  quotation := "重要数据的处理者应当明确数据安全负责人和管理机构，落实数据安全保护责任。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive DutyItem where
  | system
  | training
  | measures
  | none
  deriving DecidableEq, Repr

@[legal_model] def processorDutyItems : LegalModel (DutyItem → FactStatus) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "开展数据处理活动应当建立健全全流程数据安全管理制度、组织开展数据安全教育培训、采取相应的技术措施和其他必要措施。"
     scopeNote := "只核验第27条第1款列举的三项义务，不评价措施是否充分。"
     externalFacts := ["数据处理者是否建立全流程数据安全管理制度、组织教育培训、采取技术措施和其他必要措施。"] },
   fun d =>
     match d with
     | .none => .negated
     | _ => .established⟩

theorem processor_duty_items_iff (d : DutyItem) :
    processorDutyItems.expected d = .established ↔ d ≠ .none := by
  cases d <;> decide

theorem no_duty_item_is_a_breach :
    processorDutyItems.expected .none = .negated := rfl

@[legal_model] def networkBaseline : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "利用互联网等信息网络开展数据处理活动，应当在网络安全等级保护制度的基础上履行上述数据安全保护义务。"
     scopeNote := "只核验第二句是否适用于网络环境下的数据处理活动，不判断等级保护测评是否通过。"
     externalFacts := ["是否利用互联网等信息网络开展数据处理活动。"] },
   fun usesNetwork =>
     if usesNetwork then .established else .undetermined⟩

theorem network_processing_triggers_mlps_baseline :
    networkBaseline.expected true = .established := rfl

theorem non_network_processing_left_open :
    networkBaseline.expected false = .undetermined := rfl

@[legal_model] def importantDataOfficer : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "重要数据的处理者应当明确数据安全负责人和管理机构，落实数据安全保护责任。"
     scopeNote := "只核验是否同时明确负责人和管理机构，不评价人选是否适格。"
     externalFacts := ["是否明确数据安全负责人，是否明确数据安全管理机构。"] },
   fun hasOfficer hasUnit => if hasOfficer && hasUnit then .established else .negated⟩

theorem important_data_processor_needs_officer_and_unit (a b : Bool) :
    importantDataOfficer.expected a b = .established ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem both_officer_and_unit_satisfy_art27p2 :
    importantDataOfficer.expected true true = .established := rfl

/-! ## 第29条：风险监测、缺陷补救与事件处置 -/

@[legal_source] def art29 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 29, "1"⟩
  quotation := "开展数据处理活动应当加强风险监测，发现数据安全缺陷、漏洞等风险时，应当立即采取补救措施；发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive RiskState where
  | none
  | defectOrVuln
  | incident
  deriving DecidableEq, Repr

@[legal_model] def riskResponse : LegalModel (RiskState → FactStatus) :=
  ⟨{ source := art29
     methods := [.literal]
     conclusion := "发现数据安全缺陷、漏洞等风险时应当立即采取补救措施；发生数据安全事件时应当立即采取处置措施并按规定告知用户、报告主管部门。"
     scopeNote := "只核验何种风险状态触发本条义务，不判断风险是否达到缺陷、漏洞或者事件的程度。"
     externalFacts := ["是否发现数据安全缺陷、漏洞等风险，是否发生数据安全事件。"] },
   fun s =>
     match s with
     | .none => .negated
     | _ => .established⟩

theorem defect_or_vulnerability_triggers_remedy :
    riskResponse.expected .defectOrVuln = .established := rfl

theorem incident_triggers_response :
    riskResponse.expected .incident = .established := rfl

theorem risk_state_triggers_iff (s : RiskState) :
    riskResponse.expected s = .established ↔ s ≠ .none := by
  cases s <;> decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive IncidentStep where
  | disposal
  | notifyUsers
  | reportAuthority
  | none
  deriving DecidableEq, Repr

@[legal_model] def incidentSteps : LegalModel (IncidentStep → FactStatus) :=
  ⟨{ source := art29
     methods := [.literal]
     conclusion := "发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。"
     scopeNote := "只核验事件发生后的三项法定动作，不规定报告的格式和时限细节。"
     externalFacts := ["发生数据安全事件后是否立即处置、是否告知用户、是否向有关主管部门报告。"] },
   fun s =>
     match s with
     | .none => .negated
     | _ => .established⟩

theorem incident_steps_iff (s : IncidentStep) :
    incidentSteps.expected s = .established ↔ s ≠ .none := by
  cases s <;> decide

theorem all_three_incident_steps_required :
    incidentSteps.expected .disposal = .established ∧
    incidentSteps.expected .notifyUsers = .established ∧
    incidentSteps.expected .reportAuthority = .established := by
  decide

/-! ## 第30条：重要数据处理者的定期风险评估与报告内容 -/

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 30, "1"⟩
  quotation := "重要数据的处理者应当按照规定对其数据处理活动定期开展风险评估，并向有关主管部门报送风险评估报告。"

@[legal_source] def art30p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 30, "2"⟩
  quotation := "风险评估报告应当包括处理的重要数据的种类、数量，开展数据处理活动的情况，面临的数据安全风险及其应对措施等。"

@[legal_model] def periodicAssessmentDuty : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal]
     conclusion := "重要数据的处理者应当按照规定定期对其数据处理活动开展风险评估，并向有关主管部门报送风险评估报告。"
     scopeNote := "只核验第30条的义务主体是否限于重要数据的处理者，不规定评估周期。"
     externalFacts := ["是否为重要数据的处理者。"] },
   fun isImportantProcessor => if isImportantProcessor then .established else .negated⟩

theorem only_important_data_processors_face_periodic_assessment (b : Bool) :
    periodicAssessmentDuty.expected b = .established ↔ b = true := by
  cases b <;> decide

theorem important_data_processor_must_report_periodically :
    periodicAssessmentDuty.expected true = .established := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ReportItem where
  | kind
  | quantity
  | processingSituation
  | riskAndMeasures
  | unrelated
  deriving DecidableEq, Repr

@[legal_model] def riskReportContent : LegalModel (ReportItem → FactStatus) :=
  ⟨{ source := art30p2
     methods := [.literal]
     conclusion := "风险评估报告应当包括处理的重要数据的种类、数量，开展数据处理活动的情况，面临的数据安全风险及其应对措施等。"
     scopeNote := "只核验报告应当包含的四类内容，不对应报告格式，也不判断内容是否真实。"
     externalFacts := ["风险评估报告是否记载重要数据的种类、数量、处理活动情况、风险及应对措施。"] },
   fun i =>
     match i with
     | .unrelated => .negated
     | _ => .established⟩

theorem risk_report_content_iff (i : ReportItem) :
    riskReportContent.expected i = .established ↔ i ≠ .unrelated := by
  cases i <;> decide

theorem risk_report_covers_kind_quantity_situation_and_measures :
    riskReportContent.expected .kind = .established ∧
    riskReportContent.expected .quantity = .established ∧
    riskReportContent.expected .processingSituation = .established ∧
    riskReportContent.expected .riskAndMeasures = .established := by
  decide

/-! ## 第32条：收集数据的合法正当方式与法定目的范围 -/

@[legal_source] def art32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 32, "1"⟩
  quotation := "任何组织、个人收集数据，应当采取合法、正当的方式，不得窃取或者以其他非法方式获取数据。"

@[legal_source] def art32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 32, "2"⟩
  quotation := "法律、行政法规对收集、使用数据的目的、范围有规定的，应当在法律、行政法规规定的目的和范围内收集、使用数据。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive CollectionMethod where
  | lawfulProper
  | theft
  | otherIllegal
  deriving DecidableEq, Repr

@[legal_model] def collectionMethod : LegalModel (CollectionMethod → FactStatus) :=
  ⟨{ source := art32p1
     methods := [.literal]
     conclusion := "收集数据应当采取合法、正当的方式，不得窃取或者以其他非法方式获取数据。"
     scopeNote := "只核验收集方式是否属于合法、正当，不评价取得同意的具体形式。"
     externalFacts := ["收集数据实际采用的方式。"] },
   fun m =>
     match m with
     | .lawfulProper => .established
     | _ => .negated⟩

theorem lawful_collection_iff (m : CollectionMethod) :
    collectionMethod.expected m = .established ↔ m = .lawfulProper := by
  cases m <;> decide

theorem theft_and_illegal_obtaining_are_barred :
    collectionMethod.expected .theft = .negated ∧
    collectionMethod.expected .otherIllegal = .negated := by
  decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive StatutoryBound where
  | noStatutoryLimit
  | withinPurposeAndScope
  | outsidePurposeOrScope
  deriving DecidableEq, Repr

@[legal_model] def statutoryPurposeBound : LegalModel (StatutoryBound → FactStatus) :=
  ⟨{ source := art32p2
     methods := [.literal]
     conclusion := "法律、行政法规对收集、使用数据的目的、范围有规定的，应当在规定的目的和范围内收集、使用数据。"
     scopeNote := "只核验第32条第2款的适用情形；没有法律、行政法规规定目的范围时，本条不下结论。"
     externalFacts := ["是否有法律、行政法规对收集、使用数据的目的、范围作出规定，实际收集使用是否在目的和范围内。"] },
   fun b =>
     match b with
     | .noStatutoryLimit => .undetermined
     | .withinPurposeAndScope => .established
     | .outsidePurposeOrScope => .negated⟩

theorem statutory_bound_iff (b : StatutoryBound) :
    statutoryPurposeBound.expected b = .established ↔ b = .withinPurposeAndScope := by
  cases b <;> decide

theorem outside_statutory_purpose_or_scope_is_negated :
    statutoryPurposeBound.expected .outsidePurposeOrScope = .negated := rfl

theorem no_statutory_bound_leaves_question_open :
    statutoryPurposeBound.expected .noStatutoryLimit = .undetermined := rfl

/-! ## 第33条：数据交易中介服务的三项审查留存义务 -/

@[legal_source] def art33 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 33, "1"⟩
  quotation := "从事数据交易中介服务的机构提供服务，应当要求数据提供方说明数据来源，审核交易双方的身份，并留存审核、交易记录。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive IntermediaryDuty where
  | sourceExplanation
  | identityVerification
  | recordKeeping
  | none
  deriving DecidableEq, Repr

@[legal_model] def intermediaryDuties : LegalModel (IntermediaryDuty → FactStatus) :=
  ⟨{ source := art33
     methods := [.literal]
     conclusion := "数据交易中介服务机构应当要求数据提供方说明数据来源、审核交易双方身份，并留存审核、交易记录。"
     scopeNote := "只核验三项义务是否履行，不判断数据来源是否合法。"
     externalFacts := ["中介机构是否要求提供方说明来源、是否审核双方身份、是否留存记录。"] },
   fun d =>
     match d with
     | .none => .negated
     | _ => .established⟩

theorem intermediary_duties_iff (d : IntermediaryDuty) :
    intermediaryDuties.expected d = .established ↔ d ≠ .none := by
  cases d <;> decide

theorem intermediary_must_do_all_three :
    intermediaryDuties.expected .sourceExplanation = .established ∧
    intermediaryDuties.expected .identityVerification = .established ∧
    intermediaryDuties.expected .recordKeeping = .established := by
  decide

@[legal_model] def intermediaryCompliance : LegalModel (Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art33
     methods := [.literal]
     conclusion := "数据交易中介服务机构只有同时完成来源说明、身份审核与记录留存，才满足第33条。"
     scopeNote := "只核验三项义务是否全部完成，不评价履行的质量。"
     externalFacts := ["三项义务各自是否完成。"] },
   fun a b c => if a && b && c then .established else .negated⟩

theorem intermediary_full_compliance_iff (a b c : Bool) :
    intermediaryCompliance.expected a b c = .established ↔ a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第34条：数据处理相关服务的行政许可 -/

@[legal_source] def art34 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 34, "1"⟩
  quotation := "法律、行政法规规定提供数据处理相关服务应当取得行政许可的，服务提供者应当依法取得许可。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive LicenseStatus where
  | notRequired
  | requiredAndLicensed
  | requiredButUnlicensed
  deriving DecidableEq, Repr

@[legal_model] def dataServiceLicense : LegalModel (LicenseStatus → FactStatus) :=
  ⟨{ source := art34
     methods := [.literal]
     conclusion := "法律、行政法规规定提供数据处理相关服务应当取得行政许可的，服务提供者应当依法取得许可。"
     scopeNote := "只核验许可要求与持证状态；没有许可要求时，本条不评价。"
     externalFacts := ["法律、行政法规是否规定该项服务需取得行政许可，服务提供者是否取得许可。"] },
   fun s =>
     match s with
     | .notRequired => .undetermined
     | .requiredAndLicensed => .established
     | .requiredButUnlicensed => .negated⟩

theorem licensed_service_is_lawful :
    dataServiceLicense.expected .requiredAndLicensed = .established := rfl

theorem unlicensed_required_service_is_negated :
    dataServiceLicense.expected .requiredButUnlicensed = .negated := rfl

theorem no_license_requirement_leaves_question_open :
    dataServiceLicense.expected .notRequired = .undetermined := rfl

/-! ## 第35条：公安机关、国家安全机关调取数据的批准与配合 -/

@[legal_source] def art35 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 35, "1"⟩
  quotation := "公安机关、国家安全机关因依法维护国家安全或者侦查犯罪的需要调取数据，应当按照国家有关规定，经过严格的批准手续，依法进行，有关组织、个人应当予以配合。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive DataAccessCase where
  | approvedForNationalSecurityOrCrime
  | approvedForOtherPurpose
  | unapproved
  | none
  deriving DecidableEq, Repr

@[legal_model] def dataAccessProcedure : LegalModel (DataAccessCase → FactStatus) :=
  ⟨{ source := art35
     methods := [.literal]
     conclusion := "公安机关、国家安全机关因依法维护国家安全或者侦查犯罪需要调取数据的，应当经过严格批准手续并依法进行。"
     scopeNote := "只核验第35条的目的限定与严格批准手续，不审查批准机关的权限。"
     externalFacts := ["调取数据是否因维护国家安全或者侦查犯罪需要，是否经过严格批准手续。"] },
   fun c =>
     match c with
     | .approvedForNationalSecurityOrCrime => .established
     | _ => .negated⟩

theorem only_approved_security_or_crime_access_qualifies (c : DataAccessCase) :
    dataAccessProcedure.expected c = .established ↔
      c = .approvedForNationalSecurityOrCrime := by
  cases c <;> decide

theorem unapproved_data_access_is_negated :
    dataAccessProcedure.expected .unapproved = .negated := rfl

@[legal_model] def accessCooperation : LegalModel (DataAccessCase → FactStatus) :=
  ⟨{ source := art35
     methods := [.literal]
     conclusion := "公安机关、国家安全机关依照第35条调取数据的，有关组织、个人应当予以配合。"
     scopeNote := "只核验合法调取时配合义务是否成立；对不符合第35条的调取，不认定配合义务存在或者不存在。"
     externalFacts := ["调取行为是否符合第35条的目的与批准要求。"] },
   fun c =>
     match c with
     | .approvedForNationalSecurityOrCrime => .established
     | _ => .undetermined⟩

theorem lawful_access_creates_cooperation_duty :
    accessCooperation.expected .approvedForNationalSecurityOrCrime = .established := rfl

theorem cooperation_duty_not_established_for_defective_access (c : DataAccessCase) :
    accessCooperation.expected c = .established ↔
      c = .approvedForNationalSecurityOrCrime := by
  cases c <;> decide

/-! ## 第36条：外国司法或者执法机构的数据请求 -/

@[legal_source] def art36 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 36, "1"⟩
  quotation := "中华人民共和国主管机关根据有关法律和中华人民共和国缔结或者参加的国际条约、协定，或者按照平等互惠原则，处理外国司法或者执法机构关于提供数据的请求。非经中华人民共和国主管机关批准，境内的组织、个人不得向外国司法或者执法机构提供存储于中华人民共和国境内的数据。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ForeignRequestBasis where
  | law
  | treaty
  | reciprocity
  | none
  deriving DecidableEq, Repr

@[legal_model] def foreignRequestBasisRule : LegalModel (ForeignRequestBasis → FactStatus) :=
  ⟨{ source := art36
     methods := [.literal]
     conclusion := "中华人民共和国主管机关根据有关法律、缔结或者参加的国际条约、协定，或者按照平等互惠原则，处理外国司法或者执法机构关于提供数据的请求。"
     scopeNote := "只核验主管机关处理外国请求的依据来源，不判断具体条约或者互惠关系是否存在。"
     externalFacts := ["是否存在有关法律、国际条约、协定，或者是否按照平等互惠原则处理。"] },
   fun b =>
     match b with
     | .none => .negated
     | _ => .established⟩

theorem foreign_request_basis_iff (b : ForeignRequestBasis) :
    foreignRequestBasisRule.expected b = .established ↔ b ≠ .none := by
  cases b <;> decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ForeignDataRoute where
  | competentAuthorityChannel
  | approvedProvision
  | unapprovedProvision
  deriving DecidableEq, Repr

@[legal_model] def foreignDataProvision : LegalModel (ForeignDataRoute → FactStatus) :=
  ⟨{ source := art36
     methods := [.literal]
     conclusion := "非经中华人民共和国主管机关批准，境内的组织、个人不得向外国司法或者执法机构提供存储于中华人民共和国境内的数据。"
     scopeNote := "只核验向外国司法或者执法机构提供境内数据的途径是否经过主管机关，不评价主管机关是否应当批准。"
     externalFacts := ["数据是否存储于中华人民共和国境内，境内组织、个人向外国司法或者执法机构提供数据是否经主管机关批准。"] },
   fun r =>
     match r with
     | .unapprovedProvision => .negated
     | _ => .established⟩

theorem unapproved_foreign_provision_is_barred :
    foreignDataProvision.expected .unapprovedProvision = .negated := rfl

theorem foreign_provision_allowed_iff (r : ForeignDataRoute) :
    foreignDataProvision.expected r = .established ↔ r ≠ .unapprovedProvision := by
  cases r <;> decide

/-! ## 第38、39条：国家机关收集使用数据与政务数据安全 -/

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 38, "1"⟩
  quotation := "国家机关为履行法定职责的需要收集、使用数据，应当在其履行法定职责的范围内依照法律、行政法规规定的条件和程序进行；对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等数据应当依法予以保密，不得泄露或者非法向他人提供。"

@[legal_source] def art39 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 39, "1"⟩
  quotation := "国家机关应当依照法律、行政法规的规定，建立健全数据安全管理制度，落实数据安全保护责任，保障政务数据安全。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive StateCollectionCase where
  | withinDutyAndProcedure
  | outsideDutyScope
  | procedureViolation
  deriving DecidableEq, Repr

@[legal_model] def stateDataCollection : LegalModel (StateCollectionCase → FactStatus) :=
  ⟨{ source := art38
     methods := [.literal]
     conclusion := "国家机关为履行法定职责收集、使用数据，应当在其履行法定职责的范围内依照法律、行政法规规定的条件和程序进行。"
     scopeNote := "只核验是否在法定职责范围内并遵守法定条件程序，不评价个案中法定职责的具体内容。"
     externalFacts := ["收集、使用数据是否在履行法定职责的范围内，是否遵守法律、行政法规规定的条件和程序。"] },
   fun c =>
     match c with
     | .withinDutyAndProcedure => .established
     | _ => .negated⟩

theorem state_collection_requires_duty_scope_and_procedure (c : StateCollectionCase) :
    stateDataCollection.expected c = .established ↔ c = .withinDutyAndProcedure := by
  cases c <;> decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ConfidentialKind where
  | personalPrivacy
  | personalInfo
  | tradeSecret
  | confidentialBusinessInfo
  | other
  deriving DecidableEq, Repr

@[legal_model] def stateConfidentiality : LegalModel (ConfidentialKind → FactStatus) :=
  ⟨{ source := art38
     methods := [.literal]
     conclusion := "国家机关对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等数据，应当依法予以保密，不得泄露或者非法向他人提供。"
     scopeNote := "只核验第38条列举的保密对象；条文以「等」字列举，其他数据不当然排除保密义务。"
     externalFacts := ["国家机关在履行职责中知悉的数据是否属于个人隐私、个人信息、商业秘密、保密商务信息等。"] },
   fun k =>
     match k with
     | .other => .undetermined
     | _ => .established⟩

theorem statutory_confidentiality_iff (k : ConfidentialKind) :
    stateConfidentiality.expected k = .established ↔ k ≠ .other := by
  cases k <;> decide

theorem four_confidential_categories_are_protected :
    stateConfidentiality.expected .personalPrivacy = .established ∧
    stateConfidentiality.expected .personalInfo = .established ∧
    stateConfidentiality.expected .tradeSecret = .established ∧
    stateConfidentiality.expected .confidentialBusinessInfo = .established := by
  decide

theorem other_data_not_automatically_outside_confidentiality :
    stateConfidentiality.expected .other = .undetermined := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive StateOrganDuty where
  | managementSystem
  | responsibility
  | securityGuarantee
  | none
  deriving DecidableEq, Repr

@[legal_model] def stateOrganSecurityDuty : LegalModel (StateOrganDuty → FactStatus) :=
  ⟨{ source := art39
     methods := [.literal]
     conclusion := "国家机关应当依照法律、行政法规的规定，建立健全数据安全管理制度，落实数据安全保护责任，保障政务数据安全。"
     scopeNote := "只核验第39条列举的三项职责，不评价具体制度设计。"
     externalFacts := ["国家机关是否建立健全数据安全管理制度、是否落实数据安全保护责任、是否保障政务数据安全。"] },
   fun d =>
     match d with
     | .none => .negated
     | _ => .established⟩

theorem state_organ_duties_iff (d : StateOrganDuty) :
    stateOrganSecurityDuty.expected d = .established ↔ d ≠ .none := by
  cases d <;> decide

theorem state_organs_must_build_system_assign_responsibility_and_secure_data :
    stateOrganSecurityDuty.expected .managementSystem = .established ∧
    stateOrganSecurityDuty.expected .responsibility = .established ∧
    stateOrganSecurityDuty.expected .securityGuarantee = .established := by
  decide

/-! ## 第40条：委托建设维护电子政务系统与受托方限制 -/

@[legal_source] def art40 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_061", "2021-09-01", 40, "1"⟩
  quotation := "国家机关委托他人建设、维护电子政务系统，存储、加工政务数据，应当经过严格的批准程序，并应当监督受托方履行相应的数据安全保护义务。受托方应当依照法律、法规的规定和合同约定履行数据安全保护义务，不得擅自留存、使用、泄露或者向他人提供政务数据。"

@[legal_model] def entrustPrerequisites : LegalModel (Bool → Bool → FactStatus) :=
  ⟨{ source := art40
     methods := [.literal]
     conclusion := "国家机关委托他人建设、维护电子政务系统，存储、加工政务数据，应当经过严格的批准程序，并应当监督受托方履行数据安全保护义务。"
     scopeNote := "只核验批准程序与监督义务是否同时满足，不评价批准层级。"
     externalFacts := ["委托是否经过严格批准程序，国家机关是否监督受托方履行数据安全保护义务。"] },
   fun approved supervised => if approved && supervised then .established else .negated⟩

theorem entrusting_egovernment_requires_approval_and_supervision (a s : Bool) :
    entrustPrerequisites.expected a s = .established ↔ a = true ∧ s = true := by
  cases a <;> cases s <;> decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive EntrusteeAct where
  | authorized
  | retain
  | useData
  | disclose
  | provide
  deriving DecidableEq, Repr

@[legal_model] def entrusteeLimits : LegalModel (EntrusteeAct → FactStatus) :=
  ⟨{ source := art40
     methods := [.literal]
     conclusion := "受托方应当依照法律、法规的规定和合同约定履行数据安全保护义务，不得擅自留存、使用、泄露或者向他人提供政务数据。"
     scopeNote := "只核验受托方是否擅自实施四类行为，不判断是否已构成行政责任。"
     externalFacts := ["受托方是否留存、使用、泄露或者向他人提供政务数据，是否经过授权。"] },
   fun a =>
     match a with
     | .authorized => .established
     | _ => .negated⟩

theorem entrustee_may_not_retain_use_disclose_or_provide (a : EntrusteeAct) :
    entrusteeLimits.expected a = .established ↔ a = .authorized := by
  cases a <;> decide

theorem entrustee_authorized_action_is_lawful :
    entrusteeLimits.expected .authorized = .established := rfl

example :
    processorDutyItems.expected .system = .established ∧
    importantDataOfficer.expected true false = .negated ∧
    riskResponse.expected .incident = .established ∧
    incidentSteps.expected .notifyUsers = .established ∧
    collectionMethod.expected .theft = .negated ∧
    intermediaryDuties.expected .recordKeeping = .established ∧
    dataServiceLicense.expected .requiredButUnlicensed = .negated ∧
    dataAccessProcedure.expected .approvedForNationalSecurityOrCrime = .established ∧
    foreignDataProvision.expected .unapprovedProvision = .negated ∧
    stateConfidentiality.expected .tradeSecret = .established ∧
    entrusteeLimits.expected .useData = .negated := by
  decide

end CnLaw.Semantics.DataSecurity.Obligations