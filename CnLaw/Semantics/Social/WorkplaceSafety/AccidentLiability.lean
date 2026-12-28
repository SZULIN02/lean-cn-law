import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.CareAndAccess.Work

/-!
# 安全生产责任、事故报告与分级处罚

本模块覆盖《中华人民共和国安全生产法》（`cn_06_016`，2021 年 9 月 1 日施行）第 5、50、83、84、86、95、96、110、112、113、114、115、116、118 条。
第 24 条安全生产管理机构与人员配置已由 `CnLaw.Semantics.CareAndAccess.Work` 的 `SafetyStaff` 覆盖；
本模块显式导入该模块以复用既有成果，不重复登记或重复定义第 24 条模型。
只对条文明文规定的责任分配、报告义务、调查期限、罚款档次、按日连续处罚、关闭与从业禁止、处罚权限和赔偿义务作形式化核验；
事故等级划分标准、情节严重程度、资格吊销与拘留等仍由国务院规定或者有权机关裁量，模型保留为外部事实或未定状态。
金额一律以人民币分为单位；罚款比例以百分数整数表示，不把比例换算成可能产生舍入争议的具体金额。
-/

namespace CnLaw.Semantics.WorkplaceSafety.AccidentLiability

open CnLaw CnLaw.Organization

/-! ## 第5条：主要负责人第一责任与其他负责人范围责任 -/

@[legal_source] def art5p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 5, "1"⟩
  quotation := "生产经营单位的主要负责人是本单位安全生产第一责任人，对本单位的安全生产工作全面负责。其他负责人对职责范围内的安全生产工作负责。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive SafetyRole where
  | principal
  | otherResponsible
  deriving DecidableEq, Repr

@[legal_model] def firstResponsible : LegalModel (SafetyRole → FactStatus) :=
  ⟨{ source := art5p1
     methods := [.literal]
     conclusion := "生产经营单位的主要负责人是本单位安全生产第一责任人；其他负责人不是第一责任人。"
     scopeNote := "只核验第一责任主体身份；第一责任人的具体职责见本法第21条等规定，不在本模型内补充。"
     externalFacts := ["核验对象是生产经营单位的主要负责人还是其他负责人。"] },
   fun r =>
     match r with
     | .principal => .established
     | .otherResponsible => .negated⟩

@[legal_model] def responsibilityByScope : LegalModel (SafetyRole → Bool → FactStatus) :=
  ⟨{ source := art5p1
     methods := [.literal]
     conclusion := "主要负责人对本单位安全生产工作全面负责；其他负责人只对职责范围内的安全生产工作负责。"
     scopeNote := "把全面负责和职责范围内负责分开核验；其他负责人的具体职责范围由分工和外部事实确定。"
     externalFacts := ["相关人员是主要负责人还是其他负责人；其他负责人的职责范围是否覆盖该事项。"] },
   fun r inScope =>
     match r with
     | .principal => .established
     | .otherResponsible => if inScope then .established else .negated⟩

theorem principal_is_first_responsible :
    firstResponsible.expected .principal = .established := rfl

theorem other_responsible_not_first :
    firstResponsible.expected .otherResponsible = .negated := rfl

theorem principal_responsible_for_whole_unit :
    responsibilityByScope.expected .principal false = .established := rfl

theorem other_responsible_within_scope :
    responsibilityByScope.expected .otherResponsible true = .established := rfl

theorem other_responsible_outside_scope :
    responsibilityByScope.expected .otherResponsible false = .negated := rfl

theorem responsibility_split_principal_and_other :
    responsibilityByScope.expected .principal false = .established ∧
      responsibilityByScope.expected .otherResponsible false = .negated := by
  decide

/-! ## 第24条复用说明

第 24 条“安全生产管理机构与管理人员配置”已由既有模块
`CnLaw.Semantics.CareAndAccess.Work` 的 `SafetyStaff` 建模，并包含全称定理
`part_time_only` 与阈值定理 `hundred_and_transport`。本模块仅导入复用，
不再重复登记 `cn_06_016#24`，也不在覆盖分片中重复列出该条。 -/

/-! ## 第50条：事故抢救与调查处理期间不得擅离职守 -/

@[legal_source] def art50p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 50, "1"⟩
  quotation := "生产经营单位发生生产安全事故时，单位的主要负责人应当立即组织抢救，并不得在事故调查处理期间擅离职守。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive RescueResponse where
  | immediateRescue
  | refusedOrDelayed
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive InvestigationPresence where
  | stayedAtPost
  | leftWithoutAuthorization
  deriving DecidableEq, Repr

@[legal_model] def headRescueDuty : LegalModel (RescueResponse → FactStatus) :=
  ⟨{ source := art50p1
     methods := [.literal]
     conclusion := "发生生产安全事故时，单位主要负责人应当立即组织抢救；拒绝或者拖延组织抢救不符合该义务。"
     scopeNote := "以发生生产安全事故为前提，只核验是否立即组织抢救；抢救措施是否充分、事故等级等留作外部事实。"
     externalFacts := ["是否发生生产安全事故；主要负责人是否立即组织抢救。"] },
   fun r =>
     match r with
     | .immediateRescue => .established
     | .refusedOrDelayed => .negated⟩

@[legal_model] def investigationStayDuty : LegalModel (InvestigationPresence → FactStatus) :=
  ⟨{ source := art50p1
     methods := [.literal]
     conclusion := "事故调查处理期间，单位主要负责人不得擅离职守。"
     scopeNote := "只核验事故调查处理期间是否离开岗位以及是否属于擅离职守；调查处理期间的起止和离开岗位是否构成擅离职守，由外部事实和有权机关依法认定。"
     externalFacts := ["事故调查处理期间是否正在进行；主要负责人是否在期间内离开岗位。"] },
   fun p =>
     match p with
     | .stayedAtPost => .established
     | .leftWithoutAuthorization => .negated⟩

theorem head_must_rescue_immediately :
    headRescueDuty.expected .immediateRescue = .established := rfl

theorem refusal_or_delay_violates_rescue_duty :
    headRescueDuty.expected .refusedOrDelayed = .negated := rfl

theorem head_must_stay_during_investigation :
    investigationStayDuty.expected .stayedAtPost = .established := rfl

theorem leaving_post_without_authorization_prohibited :
    investigationStayDuty.expected .leftWithoutAuthorization = .negated := rfl

/-! ## 第83条与第84条：事故报告 -/

@[legal_source] def art83p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 83, "1"⟩
  quotation := "生产经营单位发生生产安全事故后，事故现场有关人员应当立即报告本单位负责人。"

@[legal_source] def art83p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 83, "2"⟩
  quotation := "单位负责人接到事故报告后，应当迅速采取有效措施，组织抢救，防止事故扩大，减少人员伤亡和财产损失，并按照国家有关规定立即如实报告当地负有安全生产监督管理职责的部门，不得隐瞒不报、谎报或者迟报，不得故意破坏事故现场、毁灭有关证据。"

@[legal_source] def art84p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 84, "1"⟩
  quotation := "负有安全生产监督管理职责的部门接到事故报告后，应当立即按照国家有关规定上报事故情况。负有安全生产监督管理职责的部门和有关地方人民政府对事故情况不得隐瞒不报、谎报或者迟报。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive AccidentReportConduct where
  | immediateTruthful
  | concealment
  | falseReport
  | lateReport
  | destroyEvidence
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ReportingBody where
  | responsibleDepartment
  | localGovernment
  deriving DecidableEq, Repr

@[legal_auxiliary "第84条单独使用的报告行为取值，不含第83条第2款单位负责人的现场证据禁令"]
inductive AuthorityReportConduct where
  | immediateTruthful
  | concealment
  | falseReport
  | lateReport
  deriving DecidableEq, Repr

@[legal_model] def onSceneReportDuty : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art83p1
     methods := [.literal]
     conclusion := "生产经营单位发生生产安全事故后，事故现场有关人员应当立即报告本单位负责人。"
     scopeNote := "只核验事故发生后现场人员是否负有立即报告本单位负责人的义务；报告的具体方式与时间计算留作外部事实。"
     externalFacts := ["是否发生生产安全事故；报告对象是否为本单位负责人。"] },
   fun accidentOccurred => if accidentOccurred then .established else .negated⟩

@[legal_model] def unitHeadReportConduct : LegalModel (AccidentReportConduct → FactStatus) :=
  ⟨{ source := art83p2
     methods := [.literal]
     conclusion := "单位负责人接到事故报告后，应当立即如实向当地负有安全生产监督管理职责的部门报告；不得隐瞒不报、谎报或者迟报，也不得故意破坏事故现场、毁灭有关证据。"
     scopeNote := "只核验报告及现场证据处置方式是否符合第83条第2款；是否属于「按照有关规定」以及具体报告时限留作外部事实。"
     externalFacts := ["单位负责人是否立即如实报告；是否存在隐瞒、谎报、迟报或者故意破坏现场、毁灭证据的行为。"] },
   fun conduct =>
     match conduct with
     | .immediateTruthful => .established
     | .concealment => .negated
     | .falseReport => .negated
     | .lateReport => .negated
     | .destroyEvidence => .negated⟩

@[legal_model] def authorityReportDuty : LegalModel (ReportingBody → AuthorityReportConduct → FactStatus) :=
  ⟨{ source := art84p1
     methods := [.literal]
     conclusion := "负有安全生产监督管理职责的部门接到事故报告后应当立即上报事故情况；部门和有关地方人民政府都不得对事故情况隐瞒不报、谎报或者迟报。"
     scopeNote := "只核验部门和地方人民政府的报告禁止性规则；逐级上报的具体层级、时限和国务院有关部门的特别规定留作外部事实。"
     externalFacts := ["报告主体是监管部门还是有关地方人民政府；是否存在隐瞒、谎报或者迟报。"] },
   fun _ conduct =>
     match conduct with
     | .immediateTruthful => .established
     | .concealment => .negated
     | .falseReport => .negated
     | .lateReport => .negated⟩

theorem scene_personnel_must_report_after_accident :
    onSceneReportDuty.expected true = .established := rfl

theorem no_accident_no_scene_report_duty :
    onSceneReportDuty.expected false = .negated := rfl

theorem unit_head_must_report_immediately_and_truthfully :
    unitHeadReportConduct.expected .immediateTruthful = .established := rfl

theorem concealment_violates_report_duty :
    unitHeadReportConduct.expected .concealment = .negated := rfl

theorem false_report_violates_report_duty :
    unitHeadReportConduct.expected .falseReport = .negated := rfl

theorem late_report_violates_report_duty :
    unitHeadReportConduct.expected .lateReport = .negated := rfl

theorem destroying_evidence_violates_site_duty :
    unitHeadReportConduct.expected .destroyEvidence = .negated := rfl

theorem both_department_and_government_bound_by_report_prohibition :
    authorityReportDuty.expected .responsibleDepartment .concealment = .negated ∧
      authorityReportDuty.expected .localGovernment .falseReport = .negated ∧
      authorityReportDuty.expected .responsibleDepartment .lateReport = .negated ∧
      authorityReportDuty.expected .localGovernment .immediateTruthful = .established := by
  decide

/-! ## 第86条：事故整改与批复后一年内评估 -/

@[legal_source] def art86p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 86, "1"⟩
  quotation := "事故调查处理应当按照科学严谨、依法依规、实事求是、注重实效的原则，及时、准确地查清事故原因，查明事故性质和责任，评估应急处置工作，总结事故教训，提出整改措施，并对事故责任单位和人员提出处理建议。事故调查报告应当依法及时向社会公布。事故调查和处理的具体办法由国务院制定。"

@[legal_source] def art86p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 86, "2"⟩
  quotation := "事故发生单位应当及时全面落实整改措施，负有安全生产监督管理职责的部门应当加强监督检查。"

@[legal_source] def art86p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 86, "3"⟩
  quotation := "负责事故调查处理的国务院有关部门和地方人民政府应当在批复事故调查报告后一年内，组织有关部门对事故整改和防范措施落实情况进行评估，并及时向社会公开评估结果；对不履行职责导致事故整改和防范措施没有落实的有关单位和人员，应当按照有关规定追究责任。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive EvaluationCase where
  | timelyAndPublic
  | timelyNotPublic
  | late
  | notYetApproved
  deriving DecidableEq, Repr

@[legal_model] def accidentUnitRectificationDuty : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art86p2
     methods := [.literal]
     conclusion := "事故发生单位应当及时全面落实整改措施。"
     scopeNote := "只核验事故发生单位的整改义务；整改措施是否全面、及时以及监管部门是否监督检查留作外部事实。"
     externalFacts := ["是否为事故发生单位；是否及时全面落实整改措施。"] },
   fun isAccidentUnit => if isAccidentUnit then .established else .negated⟩

@[legal_model] def postApprovalEvaluationDuty : LegalModel (EvaluationCase → FactStatus) :=
  ⟨{ source := art86p3
     methods := [.literal]
     conclusion := "负责事故调查处理的国务院有关部门和地方人民政府应当在批复事故调查报告后一年内组织评估，并及时向社会公开评估结果。"
     scopeNote := "只核验批复后一年内完成评估并公开这一法定期限和公开义务；一年按条文原表述保留为一年，不折算成固定天数。尚未批复时一年期限尚未起算，留作未定。"
     externalFacts := ["事故调查报告是否已经批复；评估是否在批复后一年内完成；评估结果是否及时向社会公开。"] },
   fun c =>
     match c with
     | .timelyAndPublic => .established
     | .timelyNotPublic => .negated
     | .late => .negated
     | .notYetApproved => .undetermined⟩

theorem accident_unit_must_rectify :
    accidentUnitRectificationDuty.expected true = .established := rfl

theorem non_accident_unit_not_reached_by_rectification_clause :
    accidentUnitRectificationDuty.expected false = .negated := rfl

theorem timely_public_evaluation_complies :
    postApprovalEvaluationDuty.expected .timelyAndPublic = .established := rfl

theorem late_evaluation_breaches_deadline :
    postApprovalEvaluationDuty.expected .late = .negated := rfl

theorem evaluation_without_public_disclosure_breaches :
    postApprovalEvaluationDuty.expected .timelyNotPublic = .negated := rfl

theorem evaluation_before_approval_left_open :
    postApprovalEvaluationDuty.expected .notYetApproved = .undetermined := rfl

/-! ## 第95条与第96条：主要负责人及其他人员的罚款 -/

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive AccidentGrade where
  | general
  | larger
  | major
  | especiallyMajor
  deriving DecidableEq, Repr

@[legal_source] def art95p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 95, "1"⟩
  quotation := "生产经营单位的主要负责人未履行本法规定的安全生产管理职责，导致发生生产安全事故的，由应急管理部门依照下列规定处以罚款：\n（一）发生一般事故的，处上一年年收入百分之四十的罚款；\n（二）发生较大事故的，处上一年年收入百分之六十的罚款；\n（三）发生重大事故的，处上一年年收入百分之八十的罚款；\n（四）发生特别重大事故的，处上一年年收入百分之一百的罚款。"

@[legal_source] def art96p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 96, "1"⟩
  quotation := "生产经营单位的其他负责人和安全生产管理人员未履行本法规定的安全生产管理职责的，责令限期改正，处一万元以上三万元以下的罚款；导致发生生产安全事故的，暂停或者吊销其与安全生产有关的资格，并处上一年年收入百分之二十以上百分之五十以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任。"

@[legal_model] def principalFineRate : LegalModel (AccidentGrade → Nat → FactStatus) :=
  ⟨{ source := art95p1
     methods := [.literal]
     conclusion := "主要负责人未履行职责导致事故的，按事故等级处上一年年收入百分之四十、百分之六十、百分之八十或者百分之一百的罚款。"
     scopeNote := "只核验法定罚款比例与事故等级的对应；前提是主要负责人未履行本法规定的安全生产管理职责并导致事故，事故等级划分标准另由国务院规定。比例以整数百分数表示，具体金额换算和舍入留作外部事实。"
     externalFacts := ["主要负责人是否未履行安全生产管理职责并导致事故；事故属于一般、较大、重大还是特别重大事故。"] },
   fun grade rate =>
     match grade with
     | .general => if rate = 40 then .established else .negated
     | .larger => if rate = 60 then .established else .negated
     | .major => if rate = 80 then .established else .negated
     | .especiallyMajor => if rate = 100 then .established else .negated⟩

@[legal_model] def otherPersonnelQualificationSanction : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art96p1
     methods := [.literal]
     conclusion := "其他负责人和安全生产管理人员未履行职责导致发生生产安全事故的，暂停或者吊销其与安全生产有关的资格。"
     scopeNote := "只核验导致事故时是否触发资格处理；未导致事故时不适用资格暂停或者吊销，是否暂停还是吊销由有权机关裁量。"
     externalFacts := ["未履行职责的是否为其他负责人或者安全生产管理人员；是否导致发生生产安全事故。"] },
   fun accidentOccurred => if accidentOccurred then .established else .negated⟩

@[legal_model] def otherPersonnelBaseFineRange : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art96p1
     methods := [.literal]
     conclusion := "其他负责人和安全生产管理人员未履行职责但未导致事故的，处一万元以上三万元以下的罚款。"
     scopeNote := "只核验未导致事故时基础罚款是否落在一万元以上三万元以下的区间；金额单位为分，一万元等于一百万分，三万元等于三百万分。"
     externalFacts := ["是否属于未导致事故的基础罚款情形；拟处罚款金额。"] },
   fun amount =>
     if 1000000 ≤ amount ∧ amount ≤ 3000000 then .established else .negated⟩

@[legal_model] def otherPersonnelAccidentFineRate : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art96p1
     methods := [.literal]
     conclusion := "其他负责人和安全生产管理人员未履行职责导致事故的，处上一年年收入百分之二十以上百分之五十以下的罚款。"
     scopeNote := "只核验导致事故时的罚款比例区间是否落在百分之二十到百分之五十之间，含本数；具体罚款金额与资格处理留作外部事实。"
     externalFacts := ["是否导致发生生产安全事故；拟按上一年年收入适用的罚款百分数。"] },
   fun rate =>
     if 20 ≤ rate ∧ rate ≤ 50 then .established else .negated⟩

theorem general_accident_principal_fine_40 :
    principalFineRate.expected .general 40 = .established := rfl

theorem larger_accident_principal_fine_60 :
    principalFineRate.expected .larger 60 = .established := rfl

theorem major_accident_principal_fine_80 :
    principalFineRate.expected .major 80 = .established := rfl

theorem especially_major_accident_principal_fine_100 :
    principalFineRate.expected .especiallyMajor 100 = .established := rfl

theorem principal_fine_rate_mismatch_rejected :
    principalFineRate.expected .general 60 = .negated ∧
      principalFineRate.expected .larger 40 = .negated := by
  decide

theorem all_principal_fine_rates :
    principalFineRate.expected .general 40 = .established ∧
      principalFineRate.expected .larger 60 = .established ∧
      principalFineRate.expected .major 80 = .established ∧
      principalFineRate.expected .especiallyMajor 100 = .established := by
  decide

theorem other_personnel_accident_triggers_qualification_sanction :
    otherPersonnelQualificationSanction.expected true = .established := rfl

theorem other_personnel_no_accident_no_qualification_sanction :
    otherPersonnelQualificationSanction.expected false = .negated := rfl

theorem other_personnel_base_fine_range_edges :
    otherPersonnelBaseFineRange.expected 1000000 = .established ∧
      otherPersonnelBaseFineRange.expected 3000000 = .established ∧
      otherPersonnelBaseFineRange.expected 999999 = .negated ∧
      otherPersonnelBaseFineRange.expected 3000001 = .negated := by
  decide

theorem other_personnel_accident_fine_range_edges :
    otherPersonnelAccidentFineRate.expected 20 = .established ∧
      otherPersonnelAccidentFineRate.expected 50 = .established ∧
      otherPersonnelAccidentFineRate.expected 19 = .negated ∧
      otherPersonnelAccidentFineRate.expected 51 = .negated := by
  decide

/-! ## 第110条：事故处置失职、逃匿与隐瞒的处罚 -/

@[legal_source] def art110p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 110, "1"⟩
  quotation := "生产经营单位的主要负责人在本单位发生生产安全事故时，不立即组织抢救或者在事故调查处理期间擅离职守或者逃匿的，给予降级、撤职的处分，并由应急管理部门处上一年年收入百分之六十至百分之一百的罚款；对逃匿的处十五日以下拘留；构成犯罪的，依照刑法有关规定追究刑事责任。"

@[legal_source] def art110p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 110, "2"⟩
  quotation := "生产经营单位的主要负责人对生产安全事故隐瞒不报、谎报或者迟报的，依照前款规定处罚。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive PrincipalMisconduct where
  | failureToRescue
  | leftPost
  | fled
  | concealment
  | falseReport
  | lateReport
  deriving DecidableEq, Repr

@[legal_model] def misconductPenaltyDuty : LegalModel (PrincipalMisconduct → FactStatus) :=
  ⟨{ source := art110p1
     methods := [.literal]
     supporting := [⟨art110p2, .relatedProvision, "第2款对隐瞒不报、谎报、迟报规定依照第1款处罚"⟩]
     conclusion := "主要负责人在事故时拒绝立即抢救、调查期间擅离职守或者逃匿的，以及隐瞒不报、谎报或者迟报事故的，都应受第110条处罚。"
     scopeNote := "只核验这些行为是否落入第110条处罚范围；处分、刑事责任以及具体罚款金额留作外部事实。"
     externalFacts := ["主要负责人是否实施相应行为；事故是否发生以及调查处理期间是否正在进行。"] },
   fun _ => .established⟩

@[legal_model] def fugitiveDetentionApplies : LegalModel (PrincipalMisconduct → FactStatus) :=
  ⟨{ source := art110p1
     methods := [.literal]
     conclusion := "第110条中只有对逃匿的行为规定拘留；不立即抢救、擅离职守、隐瞒不报、谎报、迟报本身不落入该拘留句。"
     scopeNote := "只核验拘留句的字面适用范围；拘留由公安机关依照治安管理处罚的规定决定，具体是否拘留及期限另行判断。"
     externalFacts := ["主要负责人是否逃匿；是否属于其他第110条所列行为。"] },
   fun m =>
     match m with
     | .fled => .established
     | _ => .negated⟩

@[legal_model] def misconductFineRateRange : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art110p1
     methods := [.literal]
     conclusion := "第110条罚款幅度为上一年年收入的百分之六十至百分之一百，含百分之六十和百分之一百本数。"
     scopeNote := "只核验罚款比例是否落在百分之六十到百分之一百的闭区间；具体裁量、上一年年收入和金额换算留作外部事实。"
     externalFacts := ["拟适用的上一年年收入罚款百分数。"] },
   fun rate =>
     if 60 ≤ rate ∧ rate ≤ 100 then .established else .negated⟩

@[legal_model] def fugitiveDetentionMaxDays : LegalModel (Nat → FactStatus) :=
  ⟨{ source := art110p1
     methods := [.literal]
     conclusion := "对逃匿的处十五日以下拘留，十五日含本数。"
     scopeNote := "只核验拘留期限上限是否超过十五日；十五日以下的具体裁量以及治安管理处罚程序留作外部事实。"
     externalFacts := ["拟适用的拘留天数。"] },
   fun days => if days ≤ 15 then .established else .negated⟩

theorem all_article110_misconduct_subject_to_penalty :
    ∀ m : PrincipalMisconduct, misconductPenaltyDuty.expected m = .established := by
  intro m
  cases m <;> rfl

theorem only_fleeing_triggers_detention :
    fugitiveDetentionApplies.expected .fled = .established ∧
      fugitiveDetentionApplies.expected .failureToRescue = .negated ∧
      fugitiveDetentionApplies.expected .concealment = .negated := by
  decide

theorem misconduct_fine_60_to_100 :
    misconductFineRateRange.expected 60 = .established ∧
      misconductFineRateRange.expected 100 = .established ∧
      misconductFineRateRange.expected 59 = .negated ∧
      misconductFineRateRange.expected 101 = .negated := by
  decide

theorem detention_up_to_15_days_allowed :
    fugitiveDetentionMaxDays.expected 15 = .established := rfl

theorem detention_16_days_rejected :
    fugitiveDetentionMaxDays.expected 16 = .negated := rfl

theorem concealment_punished_as_article110_paragraph1 :
    misconductPenaltyDuty.expected .concealment = .established ∧
      misconductFineRateRange.expected 60 = .established ∧
      misconductFineRateRange.expected 100 = .established := by
  decide

/-! ## 第112条：按日连续处罚 -/

@[legal_source] def art112p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 112, "1"⟩
  quotation := "生产经营单位违反本法规定，被责令改正且受到罚款处罚，拒不改正的，负有安全生产监督管理职责的部门可以自作出责令改正之日的次日起，按照原处罚数额按日连续处罚。"

@[legal_model] def continuousFineApplies : LegalModel (Bool → Bool → Bool → FactStatus) :=
  ⟨{ source := art112p1
     methods := [.literal]
     conclusion := "生产经营单位违反本法规定，就同一违法行为被责令改正且受到罚款处罚，拒不改正的，监管部门可以自作出责令改正之日的次日起，按照原处罚数额按日连续处罚。"
     scopeNote := "只核验已核定违反本法规定且三个前提对应同一违法行为时按日连续处罚的适用条件；是否违反本法、三项事实是否对应同一行为由外部事实先核定。条文规定的是「可以」，是否启动由有权部门裁量。起算日为作出责令改正之日的次日。"
     externalFacts := ["是否违反本法规定；责令改正、罚款处罚与拒不改正是否针对同一违法行为；是否被责令改正；是否受到罚款处罚；是否拒不改正。"] },
   fun ordered fined refuses =>
     if ordered && fined && refuses then .established else .negated⟩

@[legal_model] def continuousFineAmount : LegalModel (Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := art112p1
     methods := [.literal]
     conclusion := "按日连续处罚按照原处罚数额按日累计，连续处罚总额等于原罚款数额乘以连续处罚天数。"
     scopeNote := "只核验按日累计的算术关系；原处罚数额和连续处罚天数由外部事实确定，不把「次日」起算折算成日历日计算。原处罚数额为零时不能推出累计金额，留作未定。"
     externalFacts := ["原罚款数额；从作出责令改正之日次日起计算的连续处罚天数。"] },
   fun original days total =>
     match original with
     | 0 => .undetermined
     | n + 1 => if total = (n + 1) * days then .established else .negated⟩

theorem continuous_fine_not_applicable_without_refusal :
    continuousFineApplies.expected true true false = .negated := by
  decide

theorem continuous_fine_not_applicable_without_fine :
    continuousFineApplies.expected true false true = .negated := by
  decide

theorem continuous_fine_one_day_equals_original :
    continuousFineAmount.expected 100000 1 100000 = .established := by
  decide

theorem continuous_fine_three_days_triple :
    continuousFineAmount.expected 100000 3 300000 = .established := by
  decide

theorem continuous_fine_wrong_multiple_rejected :
    continuousFineAmount.expected 100000 3 299999 = .negated := by
  decide

theorem continuous_fine_zero_base_left_open :
    continuousFineAmount.expected 0 3 0 = .undetermined := rfl

/-! ## 第113条：关闭、吊销证照与从业禁止 -/

@[legal_source] def art113p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 113, "1"⟩
  quotation := "生产经营单位存在下列情形之一的，负有安全生产监督管理职责的部门应当提请地方人民政府予以关闭，有关部门应当依法吊销其有关证照。生产经营单位主要负责人五年内不得担任任何生产经营单位的主要负责人；情节严重的，终身不得担任本行业生产经营单位的主要负责人：\n（一）存在重大事故隐患，一百八十日内三次或者一年内四次受到本法规定的行政处罚的；\n（二）经停产停业整顿，仍不具备法律、行政法规和国家标准或者行业标准规定的安全生产条件的；\n（三）不具备法律、行政法规和国家标准或者行业标准规定的安全生产条件，导致发生重大、特别重大生产安全事故的；\n（四）拒不执行负有安全生产监督管理职责的部门作出的停产停业整顿决定的。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ClosureTrigger where
  | repeatPenalties
  | stillUnqualifiedAfterRectification
  | graveAccidentWhileUnqualified
  | refusesShutdownDecision
  deriving DecidableEq, Repr

@[legal_model] def closureRequired : LegalModel (ClosureTrigger → FactStatus) :=
  ⟨{ source := art113p1
     methods := [.literal]
     conclusion := "生产经营单位存在第113条四项情形之一的，负有安全生产监督管理职责的部门应当提请地方人民政府予以关闭，有关部门应当依法吊销其有关证照。"
     scopeNote := "只核验四项法定情形是否触发关闭提请和吊销证照；关闭由地方人民政府按照权限决定，具体由哪个部门吊销证照留作外部事实。"
     externalFacts := ["生产经营单位是否存在四项法定情形之一；有关部门的权限分工。"] },
   fun _ => .established⟩

@[legal_model] def fiveYearIndustryBan : LegalModel (ClosureTrigger → FactStatus) :=
  ⟨{ source := art113p1
     methods := [.literal]
     conclusion := "存在第113条关闭情形的，生产经营单位主要负责人五年内不得担任任何生产经营单位的主要负责人。"
     scopeNote := "只核验五年从业禁止适用于第113条四类关闭情形；情节严重时另有终身禁止规则，由另一模型核验。"
     externalFacts := ["生产经营单位是否存在第113条四项情形之一。"] },
   fun _ => .established⟩

@[legal_model] def lifetimeIndustryBan : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art113p1
     methods := [.literal]
     conclusion := "第113条关闭情形中，情节严重的，主要负责人终身不得担任本行业生产经营单位的主要负责人。"
     scopeNote := "只核验情节严重是否触发终身针对本行业的从业禁止；情节是否严重以及本行业的范围留作外部事实。"
     externalFacts := ["是否存在情节严重；拟禁止担任的是否属于本行业生产经营单位。"] },
   fun serious => if serious then .established else .negated⟩

@[legal_model] def repeatPenaltyClosureTrigger : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art113p1
     methods := [.literal]
     conclusion := "存在重大事故隐患，一百八十日内三次或者一年内四次受到本法规定的行政处罚的，落入第113条第（一）项关闭情形。"
     scopeNote := "只核验处罚次数达到「一百八十日内三次」或者「一年内四次」的门槛；前提是存在重大事故隐患且所受处罚属于本法规定的行政处罚，这两个事实及期间计算留作外部事实。"
     externalFacts := ["是否存在重大事故隐患；一百八十日内和一年内分别受到本法规定的行政处罚次数；期间起止计算。"] },
   fun within180 withinYear =>
     if 3 ≤ within180 then .established
     else if 4 ≤ withinYear then .established
     else .negated⟩

theorem all_closure_triggers_require_closure :
    ∀ t : ClosureTrigger, closureRequired.expected t = .established := by
  intro t
  cases t <;> rfl

theorem repeat_penalty_threshold_three_in_180 :
    repeatPenaltyClosureTrigger.expected 3 0 = .established := rfl

theorem repeat_penalty_threshold_four_in_year :
    repeatPenaltyClosureTrigger.expected 0 4 = .established := rfl

theorem repeat_penalty_below_both_thresholds :
    repeatPenaltyClosureTrigger.expected 2 3 = .negated := rfl

theorem closure_trigger_carries_five_year_ban :
    closureRequired.expected .repeatPenalties = .established ∧
      fiveYearIndustryBan.expected .repeatPenalties = .established := by
  decide

theorem serious_case_lifetime_ban :
    lifetimeIndustryBan.expected true = .established := rfl

theorem ordinary_case_not_lifetime_ban :
    lifetimeIndustryBan.expected false = .negated := rfl

/-! ## 第114条：事故单位罚款档次与加重 -/

@[legal_source] def art114p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 114, "1"⟩
  quotation := "发生生产安全事故，对负有责任的生产经营单位除要求其依法承担相应的赔偿等责任外，由应急管理部门依照下列规定处以罚款：\n（一）发生一般事故的，处三十万元以上一百万元以下的罚款；\n（二）发生较大事故的，处一百万元以上二百万元以下的罚款；\n（三）发生重大事故的，处二百万元以上一千万元以下的罚款；\n（四）发生特别重大事故的，处一千万元以上二千万元以下的罚款。"

@[legal_source] def art114p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 114, "2"⟩
  quotation := "发生生产安全事故，情节特别严重、影响特别恶劣的，应急管理部门可以按照前款罚款数额的二倍以上五倍以下对负有责任的生产经营单位处以罚款。"

@[legal_model] def accidentUnitFineBand : LegalModel (AccidentGrade → Nat → FactStatus) :=
  ⟨{ source := art114p1
     methods := [.literal]
     conclusion := "负有责任的生产经营单位按事故等级罚款：一般事故三十万元以上一百万元以下；较大事故一百万元以上二百万元以下；重大事故二百万元以上一千万元以下；特别重大事故一千万元以上二千万元以下。金额单位为分。"
     scopeNote := "只核验罚款金额是否落在对应事故等级的闭区间；条文使用以上、以下，含端点本数，因此相邻等级在端点数值上重合，但适用仍以事故等级认定为前提。事故等级标准和责任认定留作外部事实。"
     externalFacts := ["事故等级；生产经营单位是否负有责任；拟处罚款金额。"] },
   fun grade amount =>
     match grade with
     | .general =>
         if 30000000 ≤ amount ∧ amount ≤ 100000000 then .established else .negated
     | .larger =>
         if 100000000 ≤ amount ∧ amount ≤ 200000000 then .established else .negated
     | .major =>
         if 200000000 ≤ amount ∧ amount ≤ 1000000000 then .established else .negated
     | .especiallyMajor =>
         if 1000000000 ≤ amount ∧ amount ≤ 2000000000 then .established else .negated⟩

@[legal_model] def aggravatedFineCondition : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art114p2
     methods := [.literal]
     conclusion := "发生生产安全事故，情节特别严重、影响特别恶劣的，应急管理部门可以按照第1款罚款数额的二倍以上五倍以下处以罚款。"
     scopeNote := "只核验情节特别严重、影响特别恶劣两个条件是否同时具备；条文规定的是「可以」，不是必须加重，具体条件认定由有权机关判断。"
     externalFacts := ["情节是否特别严重；影响是否特别恶劣。"] },
   fun special => if special then .established else .negated⟩

@[legal_model] def aggravatedFineMultiplier : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art114p2
     methods := [.literal]
     conclusion := "加重罚款以第1款罚款数额为基数，在二倍以上五倍以下范围内确定，二倍和五倍均含本数。"
     scopeNote := "只核验拟处罚款是否落在基数的二倍至五倍闭区间；基数由第1款档次先行确定，零基数不能推出加重金额，留作未定。"
     externalFacts := ["第1款确定的罚款数额；拟加重后的罚款数额。"] },
   fun base proposed =>
     match base with
     | 0 => .undetermined
     | b + 1 =>
         if 2 * (b + 1) ≤ proposed ∧ proposed ≤ 5 * (b + 1) then .established else .negated⟩

theorem general_accident_unit_fine_band_edges :
    accidentUnitFineBand.expected .general 30000000 = .established ∧
      accidentUnitFineBand.expected .general 100000000 = .established ∧
      accidentUnitFineBand.expected .general 29999999 = .negated ∧
      accidentUnitFineBand.expected .general 100000001 = .negated := by
  decide

theorem larger_and_major_accident_fine_band_edges :
    accidentUnitFineBand.expected .larger 100000000 = .established ∧
      accidentUnitFineBand.expected .larger 200000000 = .established ∧
      accidentUnitFineBand.expected .major 200000000 = .established ∧
      accidentUnitFineBand.expected .major 1000000000 = .established := by
  decide

theorem especially_major_accident_fine_band_edges :
    accidentUnitFineBand.expected .especiallyMajor 1000000000 = .established ∧
      accidentUnitFineBand.expected .especiallyMajor 2000000000 = .established ∧
      accidentUnitFineBand.expected .especiallyMajor 999999999 = .negated ∧
      accidentUnitFineBand.expected .especiallyMajor 2000000001 = .negated := by
  decide

theorem adjacent_accident_fine_bands_share_endpoints :
    accidentUnitFineBand.expected .general 100000000 = .established ∧
      accidentUnitFineBand.expected .larger 100000000 = .established ∧
      accidentUnitFineBand.expected .larger 200000000 = .established ∧
      accidentUnitFineBand.expected .major 200000000 = .established ∧
      accidentUnitFineBand.expected .major 1000000000 = .established ∧
      accidentUnitFineBand.expected .especiallyMajor 1000000000 = .established := by
  decide

theorem special_circumstances_allow_aggravated_fine :
    aggravatedFineCondition.expected true = .established := rfl

theorem ordinary_circumstances_no_aggravated_fine_condition :
    aggravatedFineCondition.expected false = .negated := rfl

theorem aggravated_fine_lower_and_upper_edges :
    aggravatedFineMultiplier.expected 100000000 200000000 = .established ∧
      aggravatedFineMultiplier.expected 100000000 500000000 = .established ∧
      aggravatedFineMultiplier.expected 100000000 199999999 = .negated ∧
      aggravatedFineMultiplier.expected 100000000 500000001 = .negated := by
  decide

theorem aggravated_fine_zero_base_left_open :
    aggravatedFineMultiplier.expected 0 100 = .undetermined := rfl

/-! ## 第115条：处罚决定权限 -/

@[legal_source] def art115p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 115, "1"⟩
  quotation := "本法规定的行政处罚，由应急管理部门和其他负有安全生产监督管理职责的部门按照职责分工决定；其中，根据本法第九十五条、第一百一十条、第一百一十四条的规定应当给予民航、铁路、电力行业的生产经营单位及其主要负责人行政处罚的，也可以由主管的负有安全生产监督管理职责的部门进行处罚。予以关闭的行政处罚，由负有安全生产监督管理职责的部门报请县级以上人民政府按照国务院规定的权限决定；给予拘留的行政处罚，由公安机关依照治安管理处罚的规定决定。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive PenaltyAuthority where
  | emergencyManagement
  | otherSupervisoryDepartment
  | countyOrAboveGovernment
  | publicSecurityOrgan
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive RegulatedSector where
  | civilAviation
  | railway
  | electricPower
  | otherSector
  deriving DecidableEq, Repr

@[legal_model] def generalPenaltyAuthority : LegalModel (PenaltyAuthority → FactStatus) :=
  ⟨{ source := art115p1
     methods := [.literal]
     conclusion := "本法规定的行政处罚由应急管理部门和其他负有安全生产监督管理职责的部门按照职责分工决定；关闭由县级以上人民政府决定，拘留由公安机关决定。"
     scopeNote := "只核验一般处罚决定主体的分工以及关闭、拘留的特别决定主体；具体职责分工和县级以上人民政府的权限层级留作外部事实。"
     externalFacts := ["拟作出处罚的是哪一类机关；是否属于关闭或者拘留的特别规定。"] },
   fun a =>
     match a with
     | .emergencyManagement => .established
     | .otherSupervisoryDepartment => .established
     | .countyOrAboveGovernment => .negated
     | .publicSecurityOrgan => .negated⟩

@[legal_model] def closureDecisionAuthority : LegalModel (PenaltyAuthority → FactStatus) :=
  ⟨{ source := art115p1
     methods := [.literal]
     conclusion := "予以关闭的行政处罚，由负有安全生产监督管理职责的部门报请县级以上人民政府按照国务院规定的权限决定。"
     scopeNote := "只核验关闭处罚的决定主体是县级以上人民政府；监管部门负责报请，不能自行决定关闭。具体层级和权限依国务院规定留作外部事实。"
     externalFacts := ["拟作出关闭决定的是哪一级哪一类机关。"] },
   fun a =>
     match a with
     | .countyOrAboveGovernment => .established
     | _ => .negated⟩

@[legal_model] def detentionDecisionAuthority : LegalModel (PenaltyAuthority → FactStatus) :=
  ⟨{ source := art115p1
     methods := [.literal]
     conclusion := "给予拘留的行政处罚，由公安机关依照治安管理处罚的规定决定。"
     scopeNote := "只核验拘留处罚的决定主体是公安机关；拘留的实体条件和程序依照治安管理处罚的规定留作外部事实。"
     externalFacts := ["拟作出拘留决定的是哪一类机关。"] },
   fun a =>
     match a with
     | .publicSecurityOrgan => .established
     | _ => .negated⟩

@[legal_model] def sectorAlternativePenaltyAuthority : LegalModel (RegulatedSector → Bool → FactStatus) :=
  ⟨{ source := art115p1
     methods := [.literal]
     conclusion := "对民航、铁路、电力行业的生产经营单位及主要负责人，依照第95条、第110条、第114条给予处罚的，也可以由主管的负有安全生产监督管理职责的部门处罚；其他行业和其他条文不在该特别授权之内。"
     scopeNote := "只核验行业范围和条文范围两个条件是否同时满足；「可以」由主管的部门处罚并不意味着排除应急管理部门的职责分工。"
     externalFacts := ["生产经营单位是否属于民航、铁路、电力行业；处罚是否属于第95条、第110条或者第114条。"] },
   fun sector covered =>
     match sector with
     | .civilAviation => if covered then .established else .negated
     | .railway => if covered then .established else .negated
     | .electricPower => if covered then .established else .negated
     | .otherSector => .negated⟩

theorem closure_decided_by_county_or_above_government :
    closureDecisionAuthority.expected .countyOrAboveGovernment = .established ∧
      closureDecisionAuthority.expected .emergencyManagement = .negated := by
  decide

theorem detention_decided_by_public_security :
    detentionDecisionAuthority.expected .publicSecurityOrgan = .established ∧
      detentionDecisionAuthority.expected .otherSupervisoryDepartment = .negated := by
  decide

theorem civil_aviation_rail_power_have_alternative_authority :
    sectorAlternativePenaltyAuthority.expected .civilAviation true = .established ∧
      sectorAlternativePenaltyAuthority.expected .railway true = .established ∧
      sectorAlternativePenaltyAuthority.expected .electricPower true = .established := by
  decide

theorem other_sector_lacks_alternative_authority :
    sectorAlternativePenaltyAuthority.expected .otherSector true = .negated := rfl

theorem alternative_authority_only_for_95_110_114 :
    sectorAlternativePenaltyAuthority.expected .railway false = .negated := rfl

theorem general_authority_excludes_closure_and_detention_decisions :
    generalPenaltyAuthority.expected .emergencyManagement = .established ∧
      generalPenaltyAuthority.expected .countyOrAboveGovernment = .negated ∧
      generalPenaltyAuthority.expected .publicSecurityOrgan = .negated := by
  decide

/-! ## 第116条：事故赔偿与继续履行 -/

@[legal_source] def art116p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 116, "1"⟩
  quotation := "生产经营单位发生生产安全事故造成人员伤亡、他人财产损失的，应当依法承担赔偿责任；拒不承担或者其负责人逃匿的，由人民法院依法强制执行。"

@[legal_source] def art116p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 116, "2"⟩
  quotation := "生产安全事故的责任人未依法承担赔偿责任，经人民法院依法采取执行措施后，仍不能对受害人给予足额赔偿的，应当继续履行赔偿义务；受害人发现责任人有其他财产的，可以随时请求人民法院执行。"

@[legal_model] def accidentCompensationDuty : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art116p1
     methods := [.literal]
     conclusion := "发生生产安全事故造成人员伤亡、他人财产损失的，生产经营单位应当依法承担赔偿责任。"
     scopeNote := "只核验赔偿义务的发生条件；赔偿范围、数额以及拒不承担时申请法院强制执行留作外部事实。行政罚款和关闭不替代民事赔偿。"
     externalFacts := ["是否发生生产安全事故；是否造成人员伤亡或者他人财产损失。"] },
   fun causedLoss => if causedLoss then .established else .negated⟩

@[legal_model] def compensationContinuesAfterEnforcement : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art116p2
     methods := [.literal]
     conclusion := "责任人经法院采取执行措施后仍不能足额赔偿的，应当继续履行赔偿义务；发现其他财产可以随时请求法院执行。"
     scopeNote := "只核验执行措施后仍未足额赔偿时继续履行义务；执行程序和财产调查留作外部事实。"
     externalFacts := ["是否已经法院采取执行措施；是否仍未对受害人给予足额赔偿；是否发现责任人有其他财产。"] },
   fun remainsUnpaid => if remainsUnpaid then .established else .negated⟩

theorem accident_loss_triggers_compensation :
    accidentCompensationDuty.expected true = .established := rfl

theorem no_loss_no_compensation_duty :
    accidentCompensationDuty.expected false = .negated := rfl

theorem compensation_continues_after_enforcement :
    compensationContinuesAfterEnforcement.expected true = .established := rfl

theorem administrative_fine_does_not_replace_compensation
    (grade : AccidentGrade) (amount : Nat) (causedLoss : Bool)
    (_hfine : accidentUnitFineBand.expected grade amount = .established)
    (hloss : causedLoss = true) :
    accidentCompensationDuty.expected causedLoss = .established := by
  subst hloss
  rfl

theorem enforcement_does_not_extinguish_unpaid_compensation (remainsUnpaid : Bool)
    (h : remainsUnpaid = true) :
    compensationContinuesAfterEnforcement.expected remainsUnpaid = .established ∧
      accidentCompensationDuty.expected true = .established := by
  subst h
  exact ⟨rfl, rfl⟩

/-! ## 第118条：事故等级划分标准的授权 -/

@[legal_source] def art118p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 118, "1"⟩
  quotation := "本法规定的生产安全一般事故、较大事故、重大事故、特别重大事故的划分标准由国务院规定。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive AccidentGradeSource where
  | stateCouncilRule
  | otherRule
  deriving DecidableEq, Repr

@[legal_model] def accidentGradeStandardAuthority : LegalModel (AccidentGradeSource → FactStatus) :=
  ⟨{ source := art118p1
     methods := [.literal]
     conclusion := "一般事故、较大事故、重大事故、特别重大事故的划分标准由国务院规定。"
     scopeNote := "只核验事故等级划分标准的制定主体是国务院；国务院规定的具体人数、金额等标准不在本法条文中直接给出，不在本模型硬编码。"
     externalFacts := ["划分事故等级所依据的标准由哪一机关制定。"] },
   fun source =>
     match source with
     | .stateCouncilRule => .established
     | .otherRule => .negated⟩

@[legal_model] def accidentGradeKnown : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art118p1
     methods := [.literal]
     conclusion := "在国务院规定的事故等级划分标准尚未确定或者无法核对时，不能直接依据本法条文字面确定事故等级，相关等级判断留作未定。"
     scopeNote := "只核验是否存在可核对的国务院事故等级划分标准；存在时仅说明等级判断具备规范依据，不代替个案等级认定。"
     externalFacts := ["是否存在国务院制定并适用的事故等级划分标准；个案事实是否达到相应标准。"] },
   fun standardAvailable => if standardAvailable then .established else .undetermined⟩

theorem accident_grade_standard_delegated_to_state_council :
    accidentGradeStandardAuthority.expected .stateCouncilRule = .established ∧
      accidentGradeStandardAuthority.expected .otherRule = .negated := by
  decide

theorem without_state_council_standard_grade_left_open :
    accidentGradeKnown.expected false = .undetermined := rfl

/-! ## 全称充要刻画

以下定理对每个 `@[legal_model]` 的输入作全称量化，给出返回 `.established` 的充要条件；
涉及三值或零基数的模型另给出 `.undetermined` 的充要条件。点值算例仅作可读示例，
不替代下述全称定理。 -/

theorem first_responsible_iff (r : SafetyRole) :
    firstResponsible.expected r = .established ↔ r = .principal := by
  cases r <;> simp [firstResponsible]

theorem responsibility_by_scope_iff (r : SafetyRole) (inScope : Bool) :
    responsibilityByScope.expected r inScope = .established ↔
      (r = .principal ∨ (r = .otherResponsible ∧ inScope = true)) := by
  cases r <;> cases inScope <;> simp [responsibilityByScope]

theorem head_rescue_duty_iff (r : RescueResponse) :
    headRescueDuty.expected r = .established ↔ r = .immediateRescue := by
  cases r <;> simp [headRescueDuty]

theorem investigation_stay_duty_iff (p : InvestigationPresence) :
    investigationStayDuty.expected p = .established ↔ p = .stayedAtPost := by
  cases p <;> simp [investigationStayDuty]

theorem on_scene_report_duty_iff (accidentOccurred : Bool) :
    onSceneReportDuty.expected accidentOccurred = .established ↔ accidentOccurred = true := by
  by_cases h : accidentOccurred = true <;> simp_all [onSceneReportDuty]

theorem unit_head_report_conduct_iff (c : AccidentReportConduct) :
    unitHeadReportConduct.expected c = .established ↔ c = .immediateTruthful := by
  cases c <;> simp [unitHeadReportConduct]

theorem authority_report_duty_iff (body : ReportingBody) (c : AuthorityReportConduct) :
    authorityReportDuty.expected body c = .established ↔ c = .immediateTruthful := by
  cases body <;> cases c <;> simp [authorityReportDuty]

theorem accident_unit_rectification_duty_iff (isAccidentUnit : Bool) :
    accidentUnitRectificationDuty.expected isAccidentUnit = .established ↔
      isAccidentUnit = true := by
  by_cases h : isAccidentUnit = true <;> simp_all [accidentUnitRectificationDuty]

theorem post_approval_evaluation_duty_iff (c : EvaluationCase) :
    postApprovalEvaluationDuty.expected c = .established ↔ c = .timelyAndPublic := by
  cases c <;> simp [postApprovalEvaluationDuty]

theorem post_approval_evaluation_duty_undetermined_iff (c : EvaluationCase) :
    postApprovalEvaluationDuty.expected c = .undetermined ↔ c = .notYetApproved := by
  cases c <;> simp [postApprovalEvaluationDuty]

theorem principal_fine_rate_iff (grade : AccidentGrade) (rate : Nat) :
    principalFineRate.expected grade rate = .established ↔
      match grade with
      | .general => rate = 40
      | .larger => rate = 60
      | .major => rate = 80
      | .especiallyMajor => rate = 100 := by
  cases grade
  · by_cases h : rate = 40 <;> simp_all [principalFineRate]
  · by_cases h : rate = 60 <;> simp_all [principalFineRate]
  · by_cases h : rate = 80 <;> simp_all [principalFineRate]
  · by_cases h : rate = 100 <;> simp_all [principalFineRate]

theorem other_personnel_qualification_sanction_iff (accidentOccurred : Bool) :
    otherPersonnelQualificationSanction.expected accidentOccurred = .established ↔
      accidentOccurred = true := by
  by_cases h : accidentOccurred = true <;> simp_all [otherPersonnelQualificationSanction]

theorem other_personnel_base_fine_range_iff (amount : Nat) :
    otherPersonnelBaseFineRange.expected amount = .established ↔
      1000000 ≤ amount ∧ amount ≤ 3000000 := by
  by_cases h : 1000000 ≤ amount ∧ amount ≤ 3000000 <;>
    simp_all [otherPersonnelBaseFineRange]

theorem other_personnel_accident_fine_rate_iff (rate : Nat) :
    otherPersonnelAccidentFineRate.expected rate = .established ↔
      20 ≤ rate ∧ rate ≤ 50 := by
  by_cases h : 20 ≤ rate ∧ rate ≤ 50 <;> simp_all [otherPersonnelAccidentFineRate]

theorem misconduct_penalty_duty_iff (m : PrincipalMisconduct) :
    misconductPenaltyDuty.expected m = .established ↔
      (m = .failureToRescue ∨ m = .leftPost ∨ m = .fled ∨
        m = .concealment ∨ m = .falseReport ∨ m = .lateReport) := by
  cases m <;> simp [misconductPenaltyDuty]

theorem fugitive_detention_applies_iff (m : PrincipalMisconduct) :
    fugitiveDetentionApplies.expected m = .established ↔ m = .fled := by
  cases m <;> simp [fugitiveDetentionApplies]

theorem misconduct_fine_rate_range_iff (rate : Nat) :
    misconductFineRateRange.expected rate = .established ↔ 60 ≤ rate ∧ rate ≤ 100 := by
  by_cases h : 60 ≤ rate ∧ rate ≤ 100 <;> simp_all [misconductFineRateRange]

theorem fugitive_detention_max_days_iff (days : Nat) :
    fugitiveDetentionMaxDays.expected days = .established ↔ days ≤ 15 := by
  by_cases h : days ≤ 15 <;> simp_all [fugitiveDetentionMaxDays]

theorem continuous_fine_requires_all_three_conditions
    (ordered fined refuses : Bool) :
    continuousFineApplies.expected ordered fined refuses = .established ↔
      (ordered && fined && refuses) = true := by
  by_cases h : (ordered && fined && refuses) = true <;>
    simp_all [continuousFineApplies]

theorem continuous_fine_amount_iff (original days total : Nat) :
    continuousFineAmount.expected original days total = .established ↔
      original ≠ 0 ∧ total = original * days := by
  cases original with
  | zero => simp [continuousFineAmount]
  | succ n =>
      by_cases h : total = (n + 1) * days <;> simp_all [continuousFineAmount]

theorem continuous_fine_amount_undetermined_iff (original days total : Nat) :
    continuousFineAmount.expected original days total = .undetermined ↔
      original = 0 := by
  cases original with
  | zero => simp [continuousFineAmount]
  | succ n =>
      simp [continuousFineAmount]
      split <;> simp

theorem closure_required_iff (t : ClosureTrigger) :
    closureRequired.expected t = .established ↔
      (t = .repeatPenalties ∨ t = .stillUnqualifiedAfterRectification ∨
        t = .graveAccidentWhileUnqualified ∨ t = .refusesShutdownDecision) := by
  cases t <;> simp [closureRequired]

theorem five_year_industry_ban_iff (t : ClosureTrigger) :
    fiveYearIndustryBan.expected t = .established ↔
      (t = .repeatPenalties ∨ t = .stillUnqualifiedAfterRectification ∨
        t = .graveAccidentWhileUnqualified ∨ t = .refusesShutdownDecision) := by
  cases t <;> simp [fiveYearIndustryBan]

theorem lifetime_industry_ban_iff (serious : Bool) :
    lifetimeIndustryBan.expected serious = .established ↔ serious = true := by
  by_cases h : serious = true <;> simp_all [lifetimeIndustryBan]

theorem repeat_penalty_closure_trigger_iff (within180 withinYear : Nat) :
    repeatPenaltyClosureTrigger.expected within180 withinYear = .established ↔
      3 ≤ within180 ∨ 4 ≤ withinYear := by
  by_cases h1 : 3 ≤ within180
  · simp [repeatPenaltyClosureTrigger, h1]
  · by_cases h2 : 4 ≤ withinYear <;> simp_all [repeatPenaltyClosureTrigger]

theorem accident_unit_fine_band_iff (grade : AccidentGrade) (amount : Nat) :
    accidentUnitFineBand.expected grade amount = .established ↔
      match grade with
      | .general => 30000000 ≤ amount ∧ amount ≤ 100000000
      | .larger => 100000000 ≤ amount ∧ amount ≤ 200000000
      | .major => 200000000 ≤ amount ∧ amount ≤ 1000000000
      | .especiallyMajor => 1000000000 ≤ amount ∧ amount ≤ 2000000000 := by
  cases grade
  · by_cases h : 30000000 ≤ amount ∧ amount ≤ 100000000 <;>
      simp_all [accidentUnitFineBand]
  · by_cases h : 100000000 ≤ amount ∧ amount ≤ 200000000 <;>
      simp_all [accidentUnitFineBand]
  · by_cases h : 200000000 ≤ amount ∧ amount ≤ 1000000000 <;>
      simp_all [accidentUnitFineBand]
  · by_cases h : 1000000000 ≤ amount ∧ amount ≤ 2000000000 <;>
      simp_all [accidentUnitFineBand]

theorem aggravated_fine_condition_iff (special : Bool) :
    aggravatedFineCondition.expected special = .established ↔ special = true := by
  by_cases h : special = true <;> simp_all [aggravatedFineCondition]

theorem aggravated_fine_multiplier_iff (base proposed : Nat) :
    aggravatedFineMultiplier.expected base proposed = .established ↔
      0 < base ∧ 2 * base ≤ proposed ∧ proposed ≤ 5 * base := by
  cases base with
  | zero => simp [aggravatedFineMultiplier]
  | succ n =>
      by_cases h : 2 * (n + 1) ≤ proposed ∧ proposed ≤ 5 * (n + 1) <;>
        simp_all [aggravatedFineMultiplier]

theorem aggravated_fine_multiplier_undetermined_iff (base proposed : Nat) :
    aggravatedFineMultiplier.expected base proposed = .undetermined ↔ base = 0 := by
  cases base with
  | zero => simp [aggravatedFineMultiplier]
  | succ n =>
      simp [aggravatedFineMultiplier]
      split <;> simp

theorem general_penalty_authority_iff (a : PenaltyAuthority) :
    generalPenaltyAuthority.expected a = .established ↔
      (a = .emergencyManagement ∨ a = .otherSupervisoryDepartment) := by
  cases a <;> simp [generalPenaltyAuthority]

theorem closure_decision_authority_iff (a : PenaltyAuthority) :
    closureDecisionAuthority.expected a = .established ↔ a = .countyOrAboveGovernment := by
  cases a <;> simp [closureDecisionAuthority]

theorem detention_decision_authority_iff (a : PenaltyAuthority) :
    detentionDecisionAuthority.expected a = .established ↔ a = .publicSecurityOrgan := by
  cases a <;> simp [detentionDecisionAuthority]

theorem sector_alternative_penalty_authority_iff (sector : RegulatedSector) (covered : Bool) :
    sectorAlternativePenaltyAuthority.expected sector covered = .established ↔
      ((sector = .civilAviation ∨ sector = .railway ∨ sector = .electricPower) ∧
        covered = true) := by
  cases sector <;> cases covered <;> simp [sectorAlternativePenaltyAuthority]

theorem accident_compensation_duty_iff (causedLoss : Bool) :
    accidentCompensationDuty.expected causedLoss = .established ↔ causedLoss = true := by
  by_cases h : causedLoss = true <;> simp_all [accidentCompensationDuty]

theorem compensation_continues_after_enforcement_iff (remainsUnpaid : Bool) :
    compensationContinuesAfterEnforcement.expected remainsUnpaid = .established ↔
      remainsUnpaid = true := by
  by_cases h : remainsUnpaid = true <;> simp_all [compensationContinuesAfterEnforcement]

theorem accident_grade_standard_authority_iff (source : AccidentGradeSource) :
    accidentGradeStandardAuthority.expected source = .established ↔
      source = .stateCouncilRule := by
  cases source <;> simp [accidentGradeStandardAuthority]

theorem accident_grade_known_iff (standardAvailable : Bool) :
    accidentGradeKnown.expected standardAvailable = .established ↔ standardAvailable = true := by
  by_cases h : standardAvailable = true <;> simp_all [accidentGradeKnown]

theorem accident_grade_known_undetermined_iff (standardAvailable : Bool) :
    accidentGradeKnown.expected standardAvailable = .undetermined ↔ standardAvailable = false := by
  by_cases h : standardAvailable = false <;> simp_all [accidentGradeKnown]

@[legal_source] def art118p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_016", "2021-06-10", 118, "2"⟩
  quotation := "国务院应急管理部门和其他负有安全生产监督管理职责的部门应当根据各自的职责分工，制定相关行业、领域重大危险源的辨识标准和重大事故隐患的判定标准。"


/-! ## NormVerify 逐条记录投影（14 条、31 条实际记录） -/
@[legal_model, legal_non_action] inductive AccidentNormRecord where
  | norm_art5_p1_r0
  | norm_art5_p1_r1
  | norm_art50_p1_r0
  | norm_art50_p1_r1
  | norm_art83_p1_r0
  | norm_art83_p2_r0
  | norm_art83_p2_r1
  | norm_art84_p1_r0
  | norm_art84_p1_r1
  | norm_art86_p1_r0
  | norm_art86_p1_r1
  | norm_art86_p1_r2
  | norm_art86_p2_r0
  | norm_art86_p3_r0
  | norm_art86_p3_r1
  | norm_art95_p1_r0
  | norm_art96_p1_r0
  | norm_art110_p1_r0
  | norm_art110_p2_r0
  | norm_art112_p1_r0
  | norm_art113_p1_r0
  | norm_art113_p1_r1
  | norm_art114_p1_r0
  | norm_art114_p2_r0
  | norm_art115_p1_r0
  | norm_art116_p1_r0
  | norm_art116_p1_r1
  | norm_art116_p2_r0
  | norm_art116_p2_r1
  | norm_art118_p1_r0
  | norm_art118_p2_r0
  deriving DecidableEq, Repr

@[legal_model] def norm_art5_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art5p1 "实际记录：作为本单位安全生产第一责任人，对本单位的安全生产工作全面负责" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art5_p1_r0]

@[legal_model] def norm_art5_p1_r0Mapping : LegalModel.EnumerationMapping norm_art5_p1_r0Model :=
  norm_art5_p1_r0Model.mapSingleExplicit "生产经营单位的主要负责人是本单位安全生产第一责任人，对本单位的安全生产工作全面负责。" [.norm_art5_p1_r0]

@[norm_projection] def norm_art5_p1_r0Projection : LegalModel.EnumerationProjection norm_art5_p1_r0Model :=
  { relation := .duty
    paragraphRelations := [.duty, .duty]
    actor := "生产经营单位的主要负责人"
    decode := norm_art5_p1_r0Mapping.decodeExact "作为本单位安全生产第一责任人，对本单位的安全生产工作全面负责" "生产经营单位的主要负责人是本单位安全生产第一责任人，对本单位的安全生产工作全面负责。"
    auditModelOmissions := true }

@[legal_model] def norm_art5_p1_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal art5p1 "实际记录：对职责范围内的安全生产工作负责" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art5_p1_r1]

@[legal_model] def norm_art5_p1_r1Mapping : LegalModel.EnumerationMapping norm_art5_p1_r1Model :=
  norm_art5_p1_r1Model.mapSingleExplicit "其他负责人对职责范围内的安全生产工作负责。" [.norm_art5_p1_r1]

@[norm_projection] def norm_art5_p1_r1Projection : LegalModel.EnumerationProjection norm_art5_p1_r1Model :=
  { relation := .duty
    paragraphRelations := [.duty, .duty]
    actor := "生产经营单位的其他负责人"
    decode := norm_art5_p1_r1Mapping.decodeExact "对职责范围内的安全生产工作负责" "其他负责人对职责范围内的安全生产工作负责。"
    auditModelOmissions := true }

@[legal_model] def norm_art50_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art50p1 "实际记录：立即组织抢救" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art50_p1_r0]

@[legal_model] def norm_art50_p1_r0Mapping : LegalModel.EnumerationMapping norm_art50_p1_r0Model :=
  norm_art50_p1_r0Model.mapSingleExplicit "生产经营单位发生生产安全事故时，单位的主要负责人应当立即组织抢救" [.norm_art50_p1_r0]

@[norm_projection] def norm_art50_p1_r0Projection : LegalModel.EnumerationProjection norm_art50_p1_r0Model :=
  { relation := .duty
    paragraphRelations := [.duty, .prohibition]
    actor := "生产经营单位的主要负责人"
    prerequisites := ["生产经营单位发生生产安全事故"]
    proceduralTiming := some "立即"
    recordSeparators := ["，"]
    decode := norm_art50_p1_r0Mapping.decodeExact "立即组织抢救" "生产经营单位发生生产安全事故时，单位的主要负责人应当立即组织抢救"
    auditModelOmissions := true }

@[legal_model] def norm_art50_p1_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal art50p1 "实际记录：在事故调查处理期间擅离职守" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art50_p1_r1]

@[legal_model] def norm_art50_p1_r1Mapping : LegalModel.EnumerationMapping norm_art50_p1_r1Model :=
  norm_art50_p1_r1Model.mapSingleExplicit "并不得在事故调查处理期间擅离职守。" [.norm_art50_p1_r1]

@[norm_projection] def norm_art50_p1_r1Projection : LegalModel.EnumerationProjection norm_art50_p1_r1Model :=
  { relation := .prohibition
    paragraphRelations := [.duty, .prohibition]
    actor := "生产经营单位的主要负责人"
    prerequisites := ["生产经营单位发生生产安全事故"]
    proceduralTiming := some "事故调查处理期间"
    recordSeparators := ["，"]
    decode := norm_art50_p1_r1Mapping.decodeExact "在事故调查处理期间擅离职守" "并不得在事故调查处理期间擅离职守。"
    auditModelOmissions := true }

@[legal_model] def norm_art83_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art83p1 "实际记录：立即报告本单位负责人" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art83_p1_r0]

@[legal_model] def norm_art83_p1_r0Mapping : LegalModel.EnumerationMapping norm_art83_p1_r0Model :=
  norm_art83_p1_r0Model.mapSingleExplicit "生产经营单位发生生产安全事故后，事故现场有关人员应当立即报告本单位负责人。" [.norm_art83_p1_r0]

@[norm_projection] def norm_art83_p1_r0Projection : LegalModel.EnumerationProjection norm_art83_p1_r0Model :=
  { relation := .duty
    actor := "事故现场有关人员"
    prerequisites := ["生产经营单位发生生产安全事故"]
    proceduralTiming := some "立即"
    decode := norm_art83_p1_r0Mapping.decodeExact "立即报告本单位负责人" "生产经营单位发生生产安全事故后，事故现场有关人员应当立即报告本单位负责人。"
    auditModelOmissions := true }

@[legal_model] def norm_art83_p2_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art83p2 "实际记录：迅速采取有效措施，组织抢救，防止事故扩大，减少人员伤亡和财产损失，并按照国家有关规定立即如实报告当地负有安全生产监督管理职责的部门" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art83_p2_r0]

@[legal_model] def norm_art83_p2_r0Mapping : LegalModel.EnumerationMapping norm_art83_p2_r0Model :=
  norm_art83_p2_r0Model.mapSingleExplicit "单位负责人接到事故报告后，应当迅速采取有效措施，组织抢救，防止事故扩大，减少人员伤亡和财产损失，并按照国家有关规定立即如实报告当地负有安全生产监督管理职责的部门" [.norm_art83_p2_r0]

@[norm_projection] def norm_art83_p2_r0Projection : LegalModel.EnumerationProjection norm_art83_p2_r0Model :=
  { relation := .duty
    paragraphRelations := [.duty, .prohibition]
    actor := "单位负责人"
    prerequisites := ["接到事故报告"]
    proceduralTiming := some "立即"
    recordSeparators := ["，"]
    decode := norm_art83_p2_r0Mapping.decodeExact "迅速采取有效措施，组织抢救，防止事故扩大，减少人员伤亡和财产损失，并按照国家有关规定立即如实报告当地负有安全生产监督管理职责的部门" "单位负责人接到事故报告后，应当迅速采取有效措施，组织抢救，防止事故扩大，减少人员伤亡和财产损失，并按照国家有关规定立即如实报告当地负有安全生产监督管理职责的部门"
    auditModelOmissions := true }

@[legal_model] def norm_art83_p2_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal art83p2 "实际记录：隐瞒不报、谎报或者迟报，故意破坏事故现场、毁灭有关证据" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art83_p2_r1]

@[legal_model] def norm_art83_p2_r1Mapping : LegalModel.EnumerationMapping norm_art83_p2_r1Model :=
  norm_art83_p2_r1Model.mapSingleExplicit "不得隐瞒不报、谎报或者迟报，不得故意破坏事故现场、毁灭有关证据。" [.norm_art83_p2_r1]

@[norm_projection] def norm_art83_p2_r1Projection : LegalModel.EnumerationProjection norm_art83_p2_r1Model :=
  { relation := .prohibition
    paragraphRelations := [.duty, .prohibition]
    actor := "单位负责人"
    recordSeparators := ["，"]
    decode := norm_art83_p2_r1Mapping.decodeExact "隐瞒不报、谎报或者迟报，故意破坏事故现场、毁灭有关证据" "不得隐瞒不报、谎报或者迟报，不得故意破坏事故现场、毁灭有关证据。"
    auditModelOmissions := true }

@[legal_model] def norm_art84_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art84p1 "实际记录：立即按照国家有关规定上报事故情况" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art84_p1_r0]

@[legal_model] def norm_art84_p1_r0Mapping : LegalModel.EnumerationMapping norm_art84_p1_r0Model :=
  norm_art84_p1_r0Model.mapSingleExplicit "负有安全生产监督管理职责的部门接到事故报告后，应当立即按照国家有关规定上报事故情况。" [.norm_art84_p1_r0]

@[norm_projection] def norm_art84_p1_r0Projection : LegalModel.EnumerationProjection norm_art84_p1_r0Model :=
  { relation := .duty
    paragraphRelations := [.duty, .prohibition]
    actor := "负有安全生产监督管理职责的部门"
    prerequisites := ["接到事故报告"]
    proceduralTiming := some "立即"
    decode := norm_art84_p1_r0Mapping.decodeExact "立即按照国家有关规定上报事故情况" "负有安全生产监督管理职责的部门接到事故报告后，应当立即按照国家有关规定上报事故情况。"
    auditModelOmissions := true }

@[legal_model] def norm_art84_p1_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal art84p1 "实际记录：对事故情况隐瞒不报、谎报或者迟报" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art84_p1_r1]

@[legal_model] def norm_art84_p1_r1Mapping : LegalModel.EnumerationMapping norm_art84_p1_r1Model :=
  norm_art84_p1_r1Model.mapSingleExplicit "负有安全生产监督管理职责的部门和有关地方人民政府对事故情况不得隐瞒不报、谎报或者迟报。" [.norm_art84_p1_r1]

@[norm_projection] def norm_art84_p1_r1Projection : LegalModel.EnumerationProjection norm_art84_p1_r1Model :=
  { relation := .prohibition
    paragraphRelations := [.duty, .prohibition]
    actor := "负有安全生产监督管理职责的部门和有关地方人民政府"
    decode := norm_art84_p1_r1Mapping.decodeExact "对事故情况隐瞒不报、谎报或者迟报" "负有安全生产监督管理职责的部门和有关地方人民政府对事故情况不得隐瞒不报、谎报或者迟报。"
    auditModelOmissions := true }

@[legal_model] def norm_art86_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art86p1 "实际记录：按照科学严谨、依法依规、实事求是、注重实效的原则，及时、准确地查清事故原因，查明事故性质和责任，评估应急处置工作，总结事故教训，提出整改措施，并对事故责任单位和人员提出处理建议" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art86_p1_r0]

@[legal_model] def norm_art86_p1_r0Mapping : LegalModel.EnumerationMapping norm_art86_p1_r0Model :=
  norm_art86_p1_r0Model.mapSingleExplicit "事故调查处理应当按照科学严谨、依法依规、实事求是、注重实效的原则，及时、准确地查清事故原因，查明事故性质和责任，评估应急处置工作，总结事故教训，提出整改措施，并对事故责任单位和人员提出处理建议。" [.norm_art86_p1_r0]

@[norm_projection] def norm_art86_p1_r0Projection : LegalModel.EnumerationProjection norm_art86_p1_r0Model :=
  { relation := .procedure
    paragraphRelations := [.procedure, .duty, .authority]
    actor := "事故调查处理机关"
    prerequisites := ["事故调查处理"]
    decode := norm_art86_p1_r0Mapping.decodeExact "按照科学严谨、依法依规、实事求是、注重实效的原则，及时、准确地查清事故原因，查明事故性质和责任，评估应急处置工作，总结事故教训，提出整改措施，并对事故责任单位和人员提出处理建议" "事故调查处理应当按照科学严谨、依法依规、实事求是、注重实效的原则，及时、准确地查清事故原因，查明事故性质和责任，评估应急处置工作，总结事故教训，提出整改措施，并对事故责任单位和人员提出处理建议。"
    auditModelOmissions := true }

@[legal_model] def norm_art86_p1_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal art86p1 "实际记录：依法及时向社会公布事故调查报告" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art86_p1_r1]

@[legal_model] def norm_art86_p1_r1Mapping : LegalModel.EnumerationMapping norm_art86_p1_r1Model :=
  norm_art86_p1_r1Model.mapSingleExplicit "事故调查报告应当依法及时向社会公布。" [.norm_art86_p1_r1]

@[norm_projection] def norm_art86_p1_r1Projection : LegalModel.EnumerationProjection norm_art86_p1_r1Model :=
  { relation := .duty
    paragraphRelations := [.procedure, .duty, .authority]
    actor := "事故调查组"
    proceduralTiming := some "及时"
    decode := norm_art86_p1_r1Mapping.decodeExact "依法及时向社会公布事故调查报告" "事故调查报告应当依法及时向社会公布。"
    auditModelOmissions := true }

@[legal_model] def norm_art86_p1_r2Model : LegalModel (List AccidentNormRecord) :=
  .literal art86p1 "实际记录：制定事故调查和处理的具体办法" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art86_p1_r2]

@[legal_model] def norm_art86_p1_r2Mapping : LegalModel.EnumerationMapping norm_art86_p1_r2Model :=
  norm_art86_p1_r2Model.mapSingleExplicit "事故调查和处理的具体办法由国务院制定。" [.norm_art86_p1_r2]

@[norm_projection] def norm_art86_p1_r2Projection : LegalModel.EnumerationProjection norm_art86_p1_r2Model :=
  { relation := .authority
    paragraphRelations := [.procedure, .duty, .authority]
    actor := "国务院"
    decode := norm_art86_p1_r2Mapping.decodeExact "制定事故调查和处理的具体办法" "事故调查和处理的具体办法由国务院制定。"
    auditModelOmissions := true }

@[legal_model] def norm_art86_p2_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art86p2 "实际记录：及时全面落实整改措施" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art86_p2_r0]

@[legal_model] def norm_art86_p2_r0Mapping : LegalModel.EnumerationMapping norm_art86_p2_r0Model :=
  norm_art86_p2_r0Model.mapSingleExplicit "事故发生单位应当及时全面落实整改措施，负有安全生产监督管理职责的部门应当加强监督检查。" [.norm_art86_p2_r0]

@[norm_projection] def norm_art86_p2_r0Projection : LegalModel.EnumerationProjection norm_art86_p2_r0Model :=
  { relation := .duty
    actor := "事故发生单位"
    proceduralTiming := some "及时"
    decode := norm_art86_p2_r0Mapping.decodeExact "及时全面落实整改措施" "事故发生单位应当及时全面落实整改措施，负有安全生产监督管理职责的部门应当加强监督检查。"
    auditModelOmissions := true }

@[legal_model] def norm_art86_p3_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art86p3 "实际记录：组织有关部门对事故整改和防范措施落实情况进行评估，并及时向社会公开评估结果" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art86_p3_r0]

@[legal_model] def norm_art86_p3_r0Mapping : LegalModel.EnumerationMapping norm_art86_p3_r0Model :=
  norm_art86_p3_r0Model.mapSingleExplicit "负责事故调查处理的国务院有关部门和地方人民政府应当在批复事故调查报告后一年内，组织有关部门对事故整改和防范措施落实情况进行评估，并及时向社会公开评估结果；" [.norm_art86_p3_r0]

@[norm_projection] def norm_art86_p3_r0Projection : LegalModel.EnumerationProjection norm_art86_p3_r0Model :=
  { relation := .procedure
    paragraphRelations := [.procedure, .penalty]
    actor := "负责事故调查处理的国务院有关部门和地方人民政府"
    prerequisites := ["批复事故调查报告后"]
    proceduralTiming := some "一年内"
    decode := norm_art86_p3_r0Mapping.decodeExact "组织有关部门对事故整改和防范措施落实情况进行评估，并及时向社会公开评估结果" "负责事故调查处理的国务院有关部门和地方人民政府应当在批复事故调查报告后一年内，组织有关部门对事故整改和防范措施落实情况进行评估，并及时向社会公开评估结果；"
    auditModelOmissions := true }

@[legal_model] def norm_art86_p3_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal art86p3 "实际记录：追究责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art86_p3_r1]

@[legal_model] def norm_art86_p3_r1Mapping : LegalModel.EnumerationMapping norm_art86_p3_r1Model :=
  norm_art86_p3_r1Model.mapSingleExplicit "对不履行职责导致事故整改和防范措施没有落实的有关单位和人员，应当按照有关规定追究责任。" [.norm_art86_p3_r1]

@[norm_projection] def norm_art86_p3_r1Projection : LegalModel.EnumerationProjection norm_art86_p3_r1Model :=
  { relation := .penalty
    paragraphRelations := [.procedure, .penalty]
    actor := "有关单位和人员"
    prerequisites := ["不履行职责导致事故整改和防范措施没有落实"]
    decode := norm_art86_p3_r1Mapping.decodeExact "追究责任" "对不履行职责导致事故整改和防范措施没有落实的有关单位和人员，应当按照有关规定追究责任。"
    auditModelOmissions := true }

@[legal_model] def norm_art95_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal { provision := art95p1.provision, quotation := "生产经营单位的主要负责人未履行本法规定的安全生产管理职责，导致发生生产安全事故的，由应急管理部门依照下列规定处以罚款：" } "实际记录：由应急管理部门依照下列规定处以罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art95_p1_r0]

@[legal_model] def norm_art95_p1_r0Mapping : LegalModel.EnumerationMapping norm_art95_p1_r0Model :=
  norm_art95_p1_r0Model.mapSingleExplicit "生产经营单位的主要负责人未履行本法规定的安全生产管理职责，导致发生生产安全事故的，由应急管理部门依照下列规定处以罚款：" [.norm_art95_p1_r0]

@[norm_projection] def norm_art95_p1_r0Projection : LegalModel.EnumerationProjection norm_art95_p1_r0Model :=
  { relation := .penalty
    actor := "生产经营单位的主要负责人"
    prerequisites := ["未履行本法规定的安全生产管理职责，导致发生生产安全事故"]
    quantityConstraint := some "一般事故：上一年年收入百分之四十；较大事故：上一年年收入百分之六十；重大事故：上一年年收入百分之八十；特别重大事故：上一年年收入百分之一百"
    decode := norm_art95_p1_r0Mapping.decodeExact "由应急管理部门依照下列规定处以罚款" "生产经营单位的主要负责人未履行本法规定的安全生产管理职责，导致发生生产安全事故的，由应急管理部门依照下列规定处以罚款："
    auditModelOmissions := true }

@[legal_model] def norm_art96_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art96p1 "实际记录：责令限期改正，处一万元以上三万元以下的罚款；导致发生生产安全事故的，暂停或者吊销其与安全生产有关的资格，并处上一年年收入百分之二十以上百分之五十以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art96_p1_r0]

@[legal_model] def norm_art96_p1_r0Mapping : LegalModel.EnumerationMapping norm_art96_p1_r0Model :=
  norm_art96_p1_r0Model.mapSingleExplicit "生产经营单位的其他负责人和安全生产管理人员未履行本法规定的安全生产管理职责的，责令限期改正，处一万元以上三万元以下的罚款；导致发生生产安全事故的，暂停或者吊销其与安全生产有关的资格，并处上一年年收入百分之二十以上百分之五十以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任。" [.norm_art96_p1_r0]

@[norm_projection] def norm_art96_p1_r0Projection : LegalModel.EnumerationProjection norm_art96_p1_r0Model :=
  { relation := .penalty
    actor := "生产经营单位的其他负责人和安全生产管理人员"
    prerequisites := ["未履行本法规定的安全生产管理职责"]
    proceduralTiming := some "限期"
    quantityConstraint := some "一万元以上三万元以下；上一年年收入百分之二十以上百分之五十以下"
    decode := norm_art96_p1_r0Mapping.decodeExact "责令限期改正，处一万元以上三万元以下的罚款；导致发生生产安全事故的，暂停或者吊销其与安全生产有关的资格，并处上一年年收入百分之二十以上百分之五十以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任" "生产经营单位的其他负责人和安全生产管理人员未履行本法规定的安全生产管理职责的，责令限期改正，处一万元以上三万元以下的罚款；导致发生生产安全事故的，暂停或者吊销其与安全生产有关的资格，并处上一年年收入百分之二十以上百分之五十以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任。"
    auditModelOmissions := true }

@[legal_model] def norm_art110_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art110p1 "实际记录：给予降级、撤职的处分，并由应急管理部门处上一年年收入百分之六十至百分之一百的罚款；对逃匿的处十五日以下拘留；构成犯罪的，依照刑法有关规定追究刑事责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art110_p1_r0]

@[legal_model] def norm_art110_p1_r0Mapping : LegalModel.EnumerationMapping norm_art110_p1_r0Model :=
  norm_art110_p1_r0Model.mapSingleExplicit "生产经营单位的主要负责人在本单位发生生产安全事故时，不立即组织抢救或者在事故调查处理期间擅离职守或者逃匿的，给予降级、撤职的处分，并由应急管理部门处上一年年收入百分之六十至百分之一百的罚款；对逃匿的处十五日以下拘留；构成犯罪的，依照刑法有关规定追究刑事责任。" [.norm_art110_p1_r0]

@[norm_projection] def norm_art110_p1_r0Projection : LegalModel.EnumerationProjection norm_art110_p1_r0Model :=
  { relation := .penalty
    actor := "生产经营单位的主要负责人"
    prerequisites := ["本单位发生生产安全事故时，不立即组织抢救或者在事故调查处理期间擅离职守或者逃匿"]
    quantityConstraint := some "上一年年收入百分之六十至百分之一百；十五日以下拘留"
    decode := norm_art110_p1_r0Mapping.decodeExact "给予降级、撤职的处分，并由应急管理部门处上一年年收入百分之六十至百分之一百的罚款；对逃匿的处十五日以下拘留；构成犯罪的，依照刑法有关规定追究刑事责任" "生产经营单位的主要负责人在本单位发生生产安全事故时，不立即组织抢救或者在事故调查处理期间擅离职守或者逃匿的，给予降级、撤职的处分，并由应急管理部门处上一年年收入百分之六十至百分之一百的罚款；对逃匿的处十五日以下拘留；构成犯罪的，依照刑法有关规定追究刑事责任。"
    auditModelOmissions := true }

@[legal_model] def norm_art110_p2_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art110p2 "实际记录：依照前款规定处罚" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art110_p2_r0]

@[legal_model] def norm_art110_p2_r0Mapping : LegalModel.EnumerationMapping norm_art110_p2_r0Model :=
  norm_art110_p2_r0Model.mapSingleExplicit "生产经营单位的主要负责人对生产安全事故隐瞒不报、谎报或者迟报的，依照前款规定处罚。" [.norm_art110_p2_r0]

@[norm_projection] def norm_art110_p2_r0Projection : LegalModel.EnumerationProjection norm_art110_p2_r0Model :=
  { relation := .penalty
    actor := "生产经营单位的主要负责人"
    prerequisites := ["对生产安全事故隐瞒不报、谎报或者迟报"]
    decode := norm_art110_p2_r0Mapping.decodeExact "依照前款规定处罚" "生产经营单位的主要负责人对生产安全事故隐瞒不报、谎报或者迟报的，依照前款规定处罚。"
    auditModelOmissions := true }

@[legal_model] def norm_art112_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art112p1 "实际记录：按照原处罚数额按日连续处罚" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art112_p1_r0]

@[legal_model] def norm_art112_p1_r0Mapping : LegalModel.EnumerationMapping norm_art112_p1_r0Model :=
  norm_art112_p1_r0Model.mapSingleExplicit "生产经营单位违反本法规定，被责令改正且受到罚款处罚，拒不改正的，负有安全生产监督管理职责的部门可以自作出责令改正之日的次日起，按照原处罚数额按日连续处罚。" [.norm_art112_p1_r0]

@[norm_projection] def norm_art112_p1_r0Projection : LegalModel.EnumerationProjection norm_art112_p1_r0Model :=
  { relation := .penalty
    actor := "生产经营单位"
    prerequisites := ["违反本法规定，被责令改正且受到罚款处罚，拒不改正"]
    proceduralTiming := some "自作出责令改正之日的次日起"
    quantityConstraint := some "原处罚数额按日连续处罚"
    decode := norm_art112_p1_r0Mapping.decodeExact "按照原处罚数额按日连续处罚" "生产经营单位违反本法规定，被责令改正且受到罚款处罚，拒不改正的，负有安全生产监督管理职责的部门可以自作出责令改正之日的次日起，按照原处罚数额按日连续处罚。"
    auditModelOmissions := true }

@[legal_model] def norm_art113_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal { provision := art113p1.provision, quotation := "生产经营单位存在下列情形之一的，负有安全生产监督管理职责的部门应当提请地方人民政府予以关闭，有关部门应当依法吊销其有关证照。" } "实际记录：负有安全生产监督管理职责的部门应当提请地方人民政府予以关闭，有关部门应当依法吊销其有关证照" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art113_p1_r0]

@[legal_model] def norm_art113_p1_r0Mapping : LegalModel.EnumerationMapping norm_art113_p1_r0Model :=
  norm_art113_p1_r0Model.mapSingleExplicit "生产经营单位存在下列情形之一的，负有安全生产监督管理职责的部门应当提请地方人民政府予以关闭，有关部门应当依法吊销其有关证照。" [.norm_art113_p1_r0]

@[norm_projection] def norm_art113_p1_r0Projection : LegalModel.EnumerationProjection norm_art113_p1_r0Model :=
  { relation := .penalty
    actor := "生产经营单位"
    prerequisites := ["存在本条所列情形之一"]
    decode := norm_art113_p1_r0Mapping.decodeExact "负有安全生产监督管理职责的部门应当提请地方人民政府予以关闭，有关部门应当依法吊销其有关证照" "生产经营单位存在下列情形之一的，负有安全生产监督管理职责的部门应当提请地方人民政府予以关闭，有关部门应当依法吊销其有关证照。"
    auditModelOmissions := true }

@[legal_model] def norm_art113_p1_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal { provision := art113p1.provision, quotation := "生产经营单位主要负责人五年内不得担任任何生产经营单位的主要负责人；情节严重的，终身不得担任本行业生产经营单位的主要负责人：" } "实际记录：五年内不得担任任何生产经营单位的主要负责人；情节严重的，终身不得担任本行业生产经营单位的主要负责人" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art113_p1_r1]

@[legal_model] def norm_art113_p1_r1Mapping : LegalModel.EnumerationMapping norm_art113_p1_r1Model :=
  norm_art113_p1_r1Model.mapSingleExplicit "生产经营单位主要负责人五年内不得担任任何生产经营单位的主要负责人；情节严重的，终身不得担任本行业生产经营单位的主要负责人：" [.norm_art113_p1_r1]

@[norm_projection] def norm_art113_p1_r1Projection : LegalModel.EnumerationProjection norm_art113_p1_r1Model :=
  { relation := .prohibition
    actor := "生产经营单位主要负责人"
    prerequisites := ["生产经营单位存在本条所列情形之一"]
    proceduralTiming := some "五年内；终身"
    decode := norm_art113_p1_r1Mapping.decodeExact "五年内不得担任任何生产经营单位的主要负责人；情节严重的，终身不得担任本行业生产经营单位的主要负责人" "生产经营单位主要负责人五年内不得担任任何生产经营单位的主要负责人；情节严重的，终身不得担任本行业生产经营单位的主要负责人："
    auditModelOmissions := true }

@[legal_model] def norm_art114_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal { provision := art114p1.provision, quotation := "发生生产安全事故，对负有责任的生产经营单位除要求其依法承担相应的赔偿等责任外，由应急管理部门依照下列规定处以罚款：" } "实际记录：由应急管理部门依照下列规定处以罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art114_p1_r0]

@[legal_model] def norm_art114_p1_r0Mapping : LegalModel.EnumerationMapping norm_art114_p1_r0Model :=
  norm_art114_p1_r0Model.mapSingleExplicit "发生生产安全事故，对负有责任的生产经营单位除要求其依法承担相应的赔偿等责任外，由应急管理部门依照下列规定处以罚款：" [.norm_art114_p1_r0]

@[norm_projection] def norm_art114_p1_r0Projection : LegalModel.EnumerationProjection norm_art114_p1_r0Model :=
  { relation := .penalty
    actor := "负有责任的生产经营单位"
    prerequisites := ["发生生产安全事故"]
    quantityConstraint := some "一般事故：三十万元以上一百万元以下；较大事故：一百万元以上二百万元以下；重大事故：二百万元以上一千万元以下；特别重大事故：一千万元以上二千万元以下"
    decode := norm_art114_p1_r0Mapping.decodeExact "由应急管理部门依照下列规定处以罚款" "发生生产安全事故，对负有责任的生产经营单位除要求其依法承担相应的赔偿等责任外，由应急管理部门依照下列规定处以罚款："
    auditModelOmissions := true }

@[legal_model] def norm_art114_p2_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art114p2 "实际记录：应急管理部门可以按照前款罚款数额的二倍以上五倍以下处以罚款" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art114_p2_r0]

@[legal_model] def norm_art114_p2_r0Mapping : LegalModel.EnumerationMapping norm_art114_p2_r0Model :=
  norm_art114_p2_r0Model.mapSingleExplicit "发生生产安全事故，情节特别严重、影响特别恶劣的，应急管理部门可以按照前款罚款数额的二倍以上五倍以下对负有责任的生产经营单位处以罚款。" [.norm_art114_p2_r0]

@[norm_projection] def norm_art114_p2_r0Projection : LegalModel.EnumerationProjection norm_art114_p2_r0Model :=
  { relation := .penalty
    actor := "负有责任的生产经营单位"
    prerequisites := ["发生生产安全事故，情节特别严重、影响特别恶劣"]
    quantityConstraint := some "前款罚款数额的二倍以上五倍以下"
    decode := norm_art114_p2_r0Mapping.decodeExact "应急管理部门可以按照前款罚款数额的二倍以上五倍以下处以罚款" "发生生产安全事故，情节特别严重、影响特别恶劣的，应急管理部门可以按照前款罚款数额的二倍以上五倍以下对负有责任的生产经营单位处以罚款。"
    auditModelOmissions := true }

@[legal_model] def norm_art115_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art115p1 "实际记录：按照职责分工决定行政处罚；予以关闭的行政处罚，由负有安全生产监督管理职责的部门报请县级以上人民政府按照国务院规定的权限决定；给予拘留的行政处罚，由公安机关依照治安管理处罚的规定决定" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art115_p1_r0]

@[legal_model] def norm_art115_p1_r0Mapping : LegalModel.EnumerationMapping norm_art115_p1_r0Model :=
  norm_art115_p1_r0Model.mapSingleExplicit "本法规定的行政处罚，由应急管理部门和其他负有安全生产监督管理职责的部门按照职责分工决定；其中，根据本法第九十五条、第一百一十条、第一百一十四条的规定应当给予民航、铁路、电力行业的生产经营单位及其主要负责人行政处罚的，也可以由主管的负有安全生产监督管理职责的部门进行处罚。予以关闭的行政处罚，由负有安全生产监督管理职责的部门报请县级以上人民政府按照国务院规定的权限决定；给予拘留的行政处罚，由公安机关依照治安管理处罚的规定决定。" [.norm_art115_p1_r0]

@[norm_projection] def norm_art115_p1_r0Projection : LegalModel.EnumerationProjection norm_art115_p1_r0Model :=
  { relation := .procedure
    actor := "应急管理部门和其他负有安全生产监督管理职责的部门"
    prerequisites := ["本法规定的行政处罚"]
    decode := norm_art115_p1_r0Mapping.decodeExact "按照职责分工决定行政处罚；予以关闭的行政处罚，由负有安全生产监督管理职责的部门报请县级以上人民政府按照国务院规定的权限决定；给予拘留的行政处罚，由公安机关依照治安管理处罚的规定决定" "本法规定的行政处罚，由应急管理部门和其他负有安全生产监督管理职责的部门按照职责分工决定；其中，根据本法第九十五条、第一百一十条、第一百一十四条的规定应当给予民航、铁路、电力行业的生产经营单位及其主要负责人行政处罚的，也可以由主管的负有安全生产监督管理职责的部门进行处罚。予以关闭的行政处罚，由负有安全生产监督管理职责的部门报请县级以上人民政府按照国务院规定的权限决定；给予拘留的行政处罚，由公安机关依照治安管理处罚的规定决定。"
    auditModelOmissions := true }

@[legal_model] def norm_art116_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art116p1 "实际记录：依法承担赔偿责任" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art116_p1_r0]

@[legal_model] def norm_art116_p1_r0Mapping : LegalModel.EnumerationMapping norm_art116_p1_r0Model :=
  norm_art116_p1_r0Model.mapSingleExplicit "生产经营单位发生生产安全事故造成人员伤亡、他人财产损失的，应当依法承担赔偿责任；" [.norm_art116_p1_r0]

@[norm_projection] def norm_art116_p1_r0Projection : LegalModel.EnumerationProjection norm_art116_p1_r0Model :=
  { relation := .duty
    paragraphRelations := [.duty, .procedure]
    actor := "生产经营单位"
    prerequisites := ["发生生产安全事故造成人员伤亡、他人财产损失"]
    decode := norm_art116_p1_r0Mapping.decodeExact "依法承担赔偿责任" "生产经营单位发生生产安全事故造成人员伤亡、他人财产损失的，应当依法承担赔偿责任；"
    auditModelOmissions := true }

@[legal_model] def norm_art116_p1_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal art116p1 "实际记录：依法强制执行" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art116_p1_r1]

@[legal_model] def norm_art116_p1_r1Mapping : LegalModel.EnumerationMapping norm_art116_p1_r1Model :=
  norm_art116_p1_r1Model.mapSingleExplicit "拒不承担或者其负责人逃匿的，由人民法院依法强制执行。" [.norm_art116_p1_r1]

@[norm_projection] def norm_art116_p1_r1Projection : LegalModel.EnumerationProjection norm_art116_p1_r1Model :=
  { relation := .procedure
    paragraphRelations := [.duty, .procedure]
    actor := "人民法院"
    prerequisites := ["生产经营单位拒不承担赔偿责任或者其负责人逃匿"]
    decode := norm_art116_p1_r1Mapping.decodeExact "依法强制执行" "拒不承担或者其负责人逃匿的，由人民法院依法强制执行。"
    auditModelOmissions := true }

@[legal_model] def norm_art116_p2_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art116p2 "实际记录：应当继续履行赔偿义务" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art116_p2_r0]

@[legal_model] def norm_art116_p2_r0Mapping : LegalModel.EnumerationMapping norm_art116_p2_r0Model :=
  norm_art116_p2_r0Model.mapSingleExplicit "生产安全事故的责任人未依法承担赔偿责任，经人民法院依法采取执行措施后，仍不能对受害人给予足额赔偿的，应当继续履行赔偿义务；" [.norm_art116_p2_r0]

@[norm_projection] def norm_art116_p2_r0Projection : LegalModel.EnumerationProjection norm_art116_p2_r0Model :=
  { relation := .duty
    paragraphRelations := [.duty, .right]
    actor := "生产安全事故的责任人"
    prerequisites := ["未依法承担赔偿责任，经人民法院依法采取执行措施后，仍不能对受害人给予足额赔偿"]
    decode := norm_art116_p2_r0Mapping.decodeExact "应当继续履行赔偿义务" "生产安全事故的责任人未依法承担赔偿责任，经人民法院依法采取执行措施后，仍不能对受害人给予足额赔偿的，应当继续履行赔偿义务；"
    auditModelOmissions := true }

@[legal_model] def norm_art116_p2_r1Model : LegalModel (List AccidentNormRecord) :=
  .literal art116p2 "实际记录：可以随时请求人民法院执行" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art116_p2_r1]

@[legal_model] def norm_art116_p2_r1Mapping : LegalModel.EnumerationMapping norm_art116_p2_r1Model :=
  norm_art116_p2_r1Model.mapSingleExplicit "受害人发现责任人有其他财产的，可以随时请求人民法院执行。" [.norm_art116_p2_r1]

@[norm_projection] def norm_art116_p2_r1Projection : LegalModel.EnumerationProjection norm_art116_p2_r1Model :=
  { relation := .right
    paragraphRelations := [.duty, .right]
    actor := "受害人"
    prerequisites := ["发现责任人有其他财产"]
    proceduralTiming := some "随时"
    decode := norm_art116_p2_r1Mapping.decodeExact "可以随时请求人民法院执行" "受害人发现责任人有其他财产的，可以随时请求人民法院执行。"
    auditModelOmissions := true }

@[legal_model] def norm_art118_p1_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art118p1 "实际记录：规定生产安全一般事故、较大事故、重大事故、特别重大事故的划分标准" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art118_p1_r0]

@[legal_model] def norm_art118_p1_r0Mapping : LegalModel.EnumerationMapping norm_art118_p1_r0Model :=
  norm_art118_p1_r0Model.mapSingleExplicit "本法规定的生产安全一般事故、较大事故、重大事故、特别重大事故的划分标准由国务院规定。" [.norm_art118_p1_r0]

@[norm_projection] def norm_art118_p1_r0Projection : LegalModel.EnumerationProjection norm_art118_p1_r0Model :=
  { relation := .authority
    actor := "国务院"
    decode := norm_art118_p1_r0Mapping.decodeExact "规定生产安全一般事故、较大事故、重大事故、特别重大事故的划分标准" "本法规定的生产安全一般事故、较大事故、重大事故、特别重大事故的划分标准由国务院规定。"
    auditModelOmissions := true }

@[legal_model] def norm_art118_p2_r0Model : LegalModel (List AccidentNormRecord) :=
  .literal art118p2 "实际记录：制定相关行业、领域重大危险源的辨识标准和重大事故隐患的判定标准" "按主干 Norm 快照逐条记录核对，仅绑定对应结构化字段，不扩张法律规则。" [.norm_art118_p2_r0]

@[legal_model] def norm_art118_p2_r0Mapping : LegalModel.EnumerationMapping norm_art118_p2_r0Model :=
  norm_art118_p2_r0Model.mapSingleExplicit "国务院应急管理部门和其他负有安全生产监督管理职责的部门应当根据各自的职责分工，制定相关行业、领域重大危险源的辨识标准和重大事故隐患的判定标准。" [.norm_art118_p2_r0]

@[norm_projection] def norm_art118_p2_r0Projection : LegalModel.EnumerationProjection norm_art118_p2_r0Model :=
  { relation := .duty
    actor := "国务院应急管理部门和其他负有安全生产监督管理职责的部门"
    prerequisites := ["根据各自的职责分工"]
    decode := norm_art118_p2_r0Mapping.decodeExact "制定相关行业、领域重大危险源的辨识标准和重大事故隐患的判定标准" "国务院应急管理部门和其他负有安全生产监督管理职责的部门应当根据各自的职责分工，制定相关行业、领域重大危险源的辨识标准和重大事故隐患的判定标准。"
    auditModelOmissions := true }

@[legal_model] def art95p1FullTextCoverageModel : LegalModel (List AccidentNormRecord) :=
  .literal art95p1 "原文全文覆盖：第95条第1款及印刷分项。" "仅登记上游 Norm 快照未抽取的印刷分项文本覆盖，不新增 Norm 记录或法律结论。" [.norm_art95_p1_r0]

@[legal_model] def art95p1FullTextCoverageMapping : LegalModel.EnumerationMapping art95p1FullTextCoverageModel :=
  art95p1FullTextCoverageModel.mapSingleExplicit "生产经营单位的主要负责人未履行本法规定的安全生产管理职责，导致发生生产安全事故的，由应急管理部门依照下列规定处以罚款：\n（一）发生一般事故的，处上一年年收入百分之四十的罚款；\n（二）发生较大事故的，处上一年年收入百分之六十的罚款；\n（三）发生重大事故的，处上一年年收入百分之八十的罚款；\n（四）发生特别重大事故的，处上一年年收入百分之一百的罚款。" [.norm_art95_p1_r0]

@[legal_model] def art113p1FullTextCoverageModel : LegalModel (List AccidentNormRecord) :=
  .literal art113p1 "原文全文覆盖：第113条第1款及印刷分项。" "仅登记上游 Norm 快照未抽取的印刷分项文本覆盖，不新增 Norm 记录或法律结论。" [.norm_art113_p1_r0]

@[legal_model] def art113p1FullTextCoverageMapping : LegalModel.EnumerationMapping art113p1FullTextCoverageModel :=
  art113p1FullTextCoverageModel.mapSingleExplicit "生产经营单位存在下列情形之一的，负有安全生产监督管理职责的部门应当提请地方人民政府予以关闭，有关部门应当依法吊销其有关证照。生产经营单位主要负责人五年内不得担任任何生产经营单位的主要负责人；情节严重的，终身不得担任本行业生产经营单位的主要负责人：\n（一）存在重大事故隐患，一百八十日内三次或者一年内四次受到本法规定的行政处罚的；\n（二）经停产停业整顿，仍不具备法律、行政法规和国家标准或者行业标准规定的安全生产条件的；\n（三）不具备法律、行政法规和国家标准或者行业标准规定的安全生产条件，导致发生重大、特别重大生产安全事故的；\n（四）拒不执行负有安全生产监督管理职责的部门作出的停产停业整顿决定的。" [.norm_art113_p1_r0]

@[legal_model] def art114p1FullTextCoverageModel : LegalModel (List AccidentNormRecord) :=
  .literal art114p1 "原文全文覆盖：第114条第1款及印刷分项。" "仅登记上游 Norm 快照未抽取的印刷分项文本覆盖，不新增 Norm 记录或法律结论。" [.norm_art114_p1_r0]

@[legal_model] def art114p1FullTextCoverageMapping : LegalModel.EnumerationMapping art114p1FullTextCoverageModel :=
  art114p1FullTextCoverageModel.mapSingleExplicit "发生生产安全事故，对负有责任的生产经营单位除要求其依法承担相应的赔偿等责任外，由应急管理部门依照下列规定处以罚款：\n（一）发生一般事故的，处三十万元以上一百万元以下的罚款；\n（二）发生较大事故的，处一百万元以上二百万元以下的罚款；\n（三）发生重大事故的，处二百万元以上一千万元以下的罚款；\n（四）发生特别重大事故的，处一千万元以上二千万元以下的罚款。" [.norm_art114_p1_r0]

@[legal_auxiliary "核对 21 个法源锚点的条号位置，不构成新的法律判断"]
theorem all_source_article_positions_match :
    art5p1.provision.article = .ordinary 5 ∧
      art50p1.provision.article = .ordinary 50 ∧
      art83p1.provision.article = .ordinary 83 ∧
      art83p2.provision.article = .ordinary 83 ∧
      art84p1.provision.article = .ordinary 84 ∧
      art86p1.provision.article = .ordinary 86 ∧
      art86p2.provision.article = .ordinary 86 ∧
      art86p3.provision.article = .ordinary 86 ∧
      art95p1.provision.article = .ordinary 95 ∧
      art96p1.provision.article = .ordinary 96 ∧
      art110p1.provision.article = .ordinary 110 ∧
      art110p2.provision.article = .ordinary 110 ∧
      art112p1.provision.article = .ordinary 112 ∧
      art113p1.provision.article = .ordinary 113 ∧
      art114p1.provision.article = .ordinary 114 ∧
      art114p2.provision.article = .ordinary 114 ∧
      art115p1.provision.article = .ordinary 115 ∧
      art116p1.provision.article = .ordinary 116 ∧
      art116p2.provision.article = .ordinary 116 ∧
      art118p1.provision.article = .ordinary 118 ∧
      art118p2.provision.article = .ordinary 118 := by
  decide

end CnLaw.Semantics.WorkplaceSafety.AccidentLiability
