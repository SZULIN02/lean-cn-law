---

## 中华人民共和国户口登记条例（全 24 条）

《中华人民共和国户口登记条例》（`cn_04_001`）于 1958 年 1 月 9 日经第一届全国人民代表大会常务委员会第九十一次会议通过并自同日起公布施行。本专题按 1958-01-09 文本对全部 24 条建立三值事实判定规则、全称边界定理及逐条原文—规则机器核验投影。

既有文件 `CnLaw/Semantics/Administrative/PublicServices/Identity.lean` 中关于第 18 条的早期姓名变更模型与覆盖登记保持不动；本专题在同一目录下新增三个内聚模块，覆盖全部 24 条条文（含第 18 条的三态模型与原文投影）。

### 一、总则、管辖、簿册效力与立户原则（第 1 至 6 条）

模块 `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationFoundations`，命名空间 `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationFoundations`

| 条款 | 模型与定理 | 法定要件、边界与说明 |
| --- | --- | --- |
| 第 1 条 | `art1PurposesModel`、`art1_purposes_complete` | 列出维持社会秩序、保护公民权利和利益、服务社会主义建设三项立法目的。 |
| 第 2 条 | `registrationRegime`、`art2_regime_established`、`art2_regime_negated`、`art2_mutually_exclusive` | 普通中国公民依本条例履行户口登记；现役军人由军事机关依专门规定办理；境内外国人与无国籍人除法令另有规定外适用本条例。两路适用互斥。 |
| 第 3 条 | `localityJurisdictionAndOrgan`、`art3_jurisdiction_partition`、`registrationHandlingMode`、`art3_handling_mode_iff` | 城市及设派出所镇归公安派出所管辖与登记，乡及不设派出所镇归乡、镇管辖区与乡、镇人民委员会；区分单位专人协助、合作社专人协助与登记机关直接办理三类方式。 |
| 第 4 条 | `bookletIssuanceRule`、`art4_booklet_issuance_iff`、`identityProofEffect`、`art4_proof_effect_iff` | 城市、水上及设派出所镇每户发一本户口簿；农村以合作社为单位发簿、社外不发簿；载于户口登记簿或户口簿的事项均具证明公民身份效力。 |
| 第 5 条 | `householdFormationRule`、`art5_household_formation_iff` | 同主管人同居立一户以主管人为户主，单身自立一户以本人为户主，单位内部及公共宿舍共立或分别立户。注：上游结构化抽取仅覆盖末句户主申报责任，前四句保留完整逐字词义映射。 |
| 第 6 条 | `permanentResidenceCheck`、`art6_permanent_established`、`art6_permanent_negated`、`art6_boundary_witnesses` | 公民在经常居住地负有常住人口登记义务；已登记常住人口地数超过 1 处（2 处及以上）构成违反唯一常住人口原则，0 处或 1 处不构成重复登记，数量缺失保持待核。 |

### 二、出生、死亡与迁移登记（第 7 至 14 条）

模块 `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationVitalAndMigration`，命名空间 `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationVitalAndMigration`

| 条款 | 模型与定理 | 法定要件、边界与说明 |
| --- | --- | --- |
| 第 7 条 | `birthRegistrationCheck`、`art7_declarant_established`、`art7_declarant_negated`、`art7_timely_ordinary`、`art7_month_boundary_examples` | 普通婴儿由户主、亲属、抚养人或邻居在出生后一个自然月以内申报（按公历月月末截断精确计算，如 1958-01-31 对应 1958-02-28）；弃婴由收养人或育婴机关申报，不强加一个月期限。 |
| 第 8 条 | `deathRegistrationRules`、`art8_urban_and_temp_rules`、`art8_immediate_report_iff`、`art8_rural_month_boundary` | 城市死亡申报限于葬前，农村限于一个自然月以内；暂住地死亡触发暂住地机关通知常住地机关注销义务；意外事故致死或死因不明时，户主与发现人负立即报告义务。 |
| 第 9 条 | `newbornDualRegistrationDuty`、`art9_dual_duty_iff` | 婴儿活产出生后在申报出生登记前死亡的，触发同时申报出生与死亡两项登记义务；若生前已完成出生登记则不适用本条双报。 |
| 第 10 条 | `moveOutCheck`、`art10_gates_iff` | 一般迁出由本人或户主在迁出前申报；由农村迁往城市须持有劳动录用证明、学校录取证明或城市准予迁入证明三者之一；迁往边防地区须经常住地县、市、市辖区公安机关批准。 |
| 第 11 条 | `conscriptionMoveOutCheck`、`art11_conscription_iff` | 被征集服现役公民入伍前由本人或户主持入伍通知书向常住地申报迁出注销，依法不发迁移证件。 |
| 第 12 条 | `arrestDeregistrationDuty`、`art12_arrest_notice_iff` | 被逮捕人犯由逮捕机关在通知人犯家属的同时，通知常住地户口登记机关注销户口。 |
| 第 13 条 | `moveInWithinDeadline`、`art13_deadline_iff`、`noCertCredentialMatches`、`art13_nocert_match_iff`、`art13_boundary_witnesses` | 从到达迁入地起算，城市 3 日以内、农村 10 日以内申报迁入（申报日早于到达日保持待核）；无迁移证件的三类人员（复员转业退伍军人、回国华侨及留学生、被释放人员）须分别凭各自对应的法定替代证件，不可跨类混用。 |
| 第 14 条 | `supervisedMigrationCheck`、`art14_supervised_iff` | 被假释、缓刑、管制及其他依法剥夺政治权利人员迁移须经登记机关转报县、市、市辖区法院或公安机关批准方可迁出，到达迁入地后应立即申报迁入。 |

### 三、暂住、变更更正、法律责任与附则（第 15 至 24 条）

模块 `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationStayAndChanges`，命名空间 `CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationStayAndChanges`

| 条款 | 模型与定理 | 法定要件、边界与说明 |
| --- | --- | --- |
| 第 15 条 | `tempStayRules`、`art15_temp_stay_iff`、`art15_boundary_witnesses` | 常住地市、县以外城市非旅店暂住满 3 日以上（2 日不触发、3 日触发）须申报暂住登记并离开前注销；暂住旅店一律由旅店随时登记；常住地市、县以内及以外农村非旅店暂住免办暂住登记。 |
| 第 16 条 | `exceedsThreeCalendarMonths`、`extendedPrivateStayDuties`、`art16_three_month_threshold`、`art16_return_duty_iff`、`art16_calendar_boundary_witnesses` | 因私外出暂住严格超过三个自然月（如 1958-01-31 至 1958-04-30 尚未超过，1958-05-01 超过）须申请延期或办理迁移；既无延期理由又无迁移条件时应返回常住地。 |
| 第 17 条 | `changeOrCorrectionRules`、`art17_rules_iff` | 内容需变更或更正时由户主或本人申报；机关须经审查属实方予变更更正；认为必要时可向申请人索取有关证明，三项后果彼此独立。 |
| 第 18 条 | `nameChangeEligible`、`art18_name_change_iff`、`art18_age_boundary` | 未满 18 周岁需要变更姓名的，本人、父母或收养人均可申请；满 18 周岁以上只能由本人申请（17 周岁与 18 周岁为精确分界）。 |
| 第 19 条 | `householdChangeDeclarationDuty`、`art19_change_duty_iff` | 结婚、离婚、收养、认领、分户、并户、失踪、寻回或其他事由实际引起户口变动时，由户主或本人申报变更登记。 |
| 第 20 条 | `violationLiabilityRules`、`art20_liability_iff`、`art20_hotel_manager_boundary` | 覆盖五项列举违法行为（含第三项五种证件滥用行为及第五项限旅店管理人适用的旅客登记违规），按情节轻重分别导向治安管理处罚或追究刑事责任。 |
| 第 21 条 | `judicialReferralDuty`、`art21_referral_iff` | 户口登记机关在户口登记工作中发现条文所列犯罪分子时，应当提请司法机关依法追究刑事责任（忠实保留 1958 年文本历史表述）。 |
| 第 22 条 | `documentFormAuthority`、`costFeePaymentDuty`、`art22_authority_and_fee_iff` | 公安部统一制定户口簿、册、表格、证件式样，省、自治区、直辖市公安机关统筹印制；公民领取户口簿和迁移证应缴纳工本费。 |
| 第 23 条 | `separateMeasuresAuthority`、`art23_separate_measures_iff` | 民族自治地方的自治机关根据本条例精神并结合当地具体情况，可以制定单行办法。 |
| 第 24 条 | `regulationInForceOn`、`art24_commencement_boundary` | 本条例自 1958 年 1 月 9 日公布之日起施行；1958-01-08 否定、1958-01-09 成立、非法日期否定、日期缺失待核。 |
