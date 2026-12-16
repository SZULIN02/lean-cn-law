---

## 数据安全法 · 数据处理者义务、交易中介、调取配合与政务数据

[《数据安全法》](https://www.cac.gov.cn/2021-06/11/c_1624994566919140.htm)（`cn_05_061`，2021年9月1日起施行）第27、29、30、32–36、38–40条。[模型与引文](../../../CnLaw/Semantics/Economic/DataSecurity/Obligations.lean)位于 `CnLaw.Semantics.DataSecurity.Obligations`。

| 条款 | 如何核对 | 公开定理 |
| --- | --- | --- |
| 第27条第1款 | 开展数据处理活动应当建立全流程数据安全管理制度、组织教育培训、采取技术措施和其他必要措施；利用互联网等信息网络开展的，还应当在网络安全等级保护制度基础上履行义务。 | `processor_duty_items_iff`、`network_processing_triggers_mlps_baseline` |
| 第27条第2款 | 重要数据的处理者应当同时明确数据安全负责人和管理机构，缺一项即不符合本款。 | `important_data_processor_needs_officer_and_unit`、`both_officer_and_unit_satisfy_art27p2` |
| 第29条 | 发现数据安全缺陷、漏洞等风险的，立即采取补救措施；发生数据安全事件的，立即处置、告知用户并向有关主管部门报告。 | `risk_state_triggers_iff`、`all_three_incident_steps_required` |
| 第30条 | 定期风险评估与报送报告只对重要数据处理者设定义务；报告应包含重要数据的种类、数量、处理活动情况、风险及应对措施。 | `only_important_data_processors_face_periodic_assessment`、`risk_report_covers_kind_quantity_situation_and_measures` |
| 第32条 | 收集数据应当采取合法、正当方式，窃取或者其他非法方式被否定；法律、行政法规规定目的和范围的，超出目的或者范围被否定，没有规定的保留待核。 | `lawful_collection_iff`、`statutory_bound_iff` |
| 第33条 | 数据交易中介服务机构应同时完成三项动作：要求提供方说明来源、审核交易双方身份、留存审核和交易记录。 | `intermediary_full_compliance_iff`、`intermediary_must_do_all_three` |
| 第34条 | 法律、行政法规要求许可的，取得许可才符合本款；要求许可而未取得被否定；没有许可要求的保留待核。 | `licensed_service_is_lawful`、`unlicensed_required_service_is_negated` |
| 第35条 | 公安机关、国家安全机关调取数据，限于维护国家安全或者侦查犯罪需要并经过严格批准手续；只有合法调取才产生有关组织和个人的配合义务。 | `only_approved_security_or_crime_access_qualifies`、`cooperation_duty_not_established_for_defective_access` |
| 第36条 | 主管机关根据法律、条约、协定或者平等互惠原则处理外国司法或者执法机构的请求；未经批准向外国司法或者执法机构提供境内数据被否定。 | `foreign_request_basis_iff`、`foreign_provision_allowed_iff` |
| 第38条 | 国家机关收集、使用数据须在法定职责范围内并遵守法定条件程序；对知悉的个人隐私、个人信息、商业秘密、保密商务信息等应当保密，条文的「等」字使其他数据不当然排除义务。 | `state_collection_requires_duty_scope_and_procedure`、`four_confidential_categories_are_protected` |
| 第39条 | 国家机关应当建立数据安全管理制度、落实数据安全保护责任、保障政务数据安全。 | `state_organ_duties_iff`、`state_organs_must_build_system_assign_responsibility_and_secure_data` |
| 第40条 | 委托建设、维护电子政务系统或者存储、加工政务数据，须经严格批准程序并监督受托方；受托方不得擅自留存、使用、泄露或者向他人提供政务数据。 | `entrusting_egovernment_requires_approval_and_supervision`、`entrustee_may_not_retain_use_disclose_or_provide` |

本专题不覆盖第28条倡导性规定与第31条重要数据出境的转致规定。「等」字列举在第38条按开放列举处理：列举内的四类数据确定属于保密对象，其他数据保留待核。未取得许可、未明确负责人或者管理机构等情形仅在模型内核验为不符合相应条文，不代替行政处罚、刑事责任等法律评价；个案中的风险程度、措施充分性、许可要求是否存在均留作外部事实。