## 安全生产责任、事故报告与分级处罚（`CnLaw/Semantics/Social/WorkplaceSafety/AccidentLiability.lean`）

[形式化模型](../../../CnLaw/Semantics/Social/WorkplaceSafety/AccidentLiability.lean)

模块 `CnLaw.Semantics.Social.WorkplaceSafety.AccidentLiability`，命名空间 `CnLaw.Semantics.WorkplaceSafety.AccidentLiability`。

本专题依据《中华人民共和国安全生产法》（2021 年 6 月 10 日修正，2021 年 9 月 1 日施行，版别键 2021-06-10，`cn_06_016`）第 5 条、第 50 条、第 83 条、第 84 条、第 86 条、第 95 条、第 96 条、第 110 条、第 112 条、第 113 条、第 114 条、第 115 条、第 116 条、第 118 条，把"谁负责""怎么报告和整改""罚多少""谁能处罚""赔不赔"分开建。第 24 条的安全管理机构与专职、兼职人员配置已经由 `CnLaw.Semantics.Social.CareAndAccess.Work` 建模，本模块直接导入复用，不再重复登记该条。模块共 1624 行、113 条公开定理，含原有 34 个专题语义模型，新增 31 个 NormVerify 记录模型及对应枚举映射，并为第 95、113、114 条完整段落补 3 个全文覆盖辅助模型及枚举映射（`@[legal_model]` 声明共 104 条）、21 个 `@[legal_source]` 法源锚点、13 个 `@[legal_auxiliary]` 枚举/辅助声明（另有 1 处元定理注解）和 31 条 `@[norm_projection]` 投影；投影覆盖本模块 14 条主干 NormVerify 的全部 31 条实际记录。第 95、113、114 条因上游 `CnLawNational.N` 只截取引出句、遗漏印刷分项，按实际只核销已抽取部分并诚实保留 `partial`，不把未抽取分项伪造成已映射；另以 3 个全文覆盖辅助模型登记完整段落的文本词项覆盖，仅用于满足源文本分句覆盖检查，不新增 Norm 记录或投影；金额以人民币分为整数单位，罚款比例以整数百分数表示。没有在本模块展开的条文和程序仍留在本专题范围之外。

**全称刻画与边界**：模块单设"全称充要刻画"章节，对全部 34 个专题 `@[legal_model]` 语义模型给出覆盖每个输入取值的全称充要定理；31 条 NormVerify 记录投影另行逐记录绑定，不改变这一全称刻画范围；对存在信息不足分支的第 86、112、114、118 条模型另配 `_undetermined_iff` 定理，说明何时不能推出成立或否定。第 112 条的三个前提和总额公式、第 116 条的赔偿义务与执行后继续履行均以全称或关系命题表述，不再只验证单点算例。第 50 条只区分"在岗"与"擅自离岗"两类事实，是否离开岗位、是否经有权机关认定为擅离职守，交由外部事实和有权机关认定；条文没有规定"经批准离开"的例外，模型也不添加该例外。

| 条文 | 待澄清之处 | 核心全称定理 |
|---|---|---|
| 第 5 条 | 主要负责人是安全生产第一责任人，对本单位安全生产工作全面负责；其他负责人不是第一责任人，只对职责范围内的安全生产工作负责 | `first_responsible_iff`、`responsibility_by_scope_iff` |
| 第 50 条 | 事故发生时主要负责人应立即组织抢救；事故调查处理期间不得擅离职守，是否擅离职守由外部事实和有权机关认定 | `head_rescue_duty_iff`、`investigation_stay_duty_iff` |
| 第 83 条 | 现场人员应立即报告本单位负责人；单位负责人应立即如实报告监管部门，不得隐瞒不报、谎报、迟报，也不得故意破坏事故现场、毁灭有关证据 | `on_scene_report_duty_iff`、`unit_head_report_conduct_iff` |
| 第 84 条 | 负有安全生产监督管理职责的部门接到事故报告后应立即上报；部门和有关地方人民政府都不得隐瞒不报、谎报或者迟报。模型把报告主体与行为分开，不把"毁灭证据"混入本条报告行为 | `authority_report_duty_iff` |
| 第 86 条 | 事故发生单位应及时全面落实整改措施；负责事故调查处理的国务院有关部门和地方人民政府应在批复事故调查报告后一年内组织评估并及时向社会公开。尚未批复时一年期限尚未起算，留作未定 | `accident_unit_rectification_duty_iff`、`post_approval_evaluation_duty_iff`、`post_approval_evaluation_duty_undetermined_iff` |
| 第 95 条 | 主要负责人未履行职责导致事故的，按一般、较大、重大、特别重大事故分别处上一年年收入 40%、60%、80%、100% 的罚款 | `principal_fine_rate_iff` |
| 第 96 条 | 其他负责人和安全生产管理人员未履行职责的，处 1 万元至 3 万元罚款；导致事故的，暂停或者吊销相关资格，并处上一年年收入 20% 至 50% 的罚款。两个区间均含端点 | `other_personnel_qualification_sanction_iff`、`other_personnel_base_fine_range_iff`、`other_personnel_accident_fine_rate_iff` |
| 第 110 条 | 主要负责人不立即抢救、调查期间擅离职守或者逃匿的，以及隐瞒不报、谎报、迟报事故的，均按本条第 1 款处罚；罚款幅度为上一年年收入 60% 至 100%。拘留句只针对逃匿，对逃匿的处十五日以下拘留，十五日含本数 | `misconduct_penalty_duty_iff`、`fugitive_detention_applies_iff`、`misconduct_fine_rate_range_iff`、`fugitive_detention_max_days_iff` |
| 第 112 条 | 生产经营单位违反本法规定，就同一违法行为被责令改正、受到罚款处罚且拒不改正的，监管部门可以自责令改正次日起按原处罚数额按日连续处罚；是否违反本法及三项事实是否针对同一行为由外部事实先核定。总额等于原处罚数额乘连续处罚天数，零基数不代入乘法，留作未定 | `continuous_fine_requires_all_three_conditions`、`continuous_fine_amount_iff`、`continuous_fine_amount_undetermined_iff` |
| 第 113 条 | 四项关闭情形均触发监管部门提请地方人民政府关闭、有关部门依法吊销证照，以及主要负责人五年内不得担任任何生产经营单位主要负责人；情节严重的，终身不得担任本行业主要负责人。第（一）项以存在重大事故隐患且一百八十日内三次或者一年内四次受到本法规定的行政处罚为前提 | `closure_required_iff`、`five_year_industry_ban_iff`、`lifetime_industry_ban_iff`、`repeat_penalty_closure_trigger_iff` |
| 第 114 条 | 事故单位罚款区间：一般事故 30 万元至 100 万元，较大事故 100 万元至 200 万元，重大事故 200 万元至 1000 万元，特别重大事故 1000 万元至 2000 万元；相邻区间共享端点。情节特别严重、影响特别恶劣的，可按第 1 款数额的 2 倍至 5 倍罚款，均为可以而非必须 | `accident_unit_fine_band_iff`、`aggravated_fine_condition_iff`、`aggravated_fine_multiplier_iff`、`aggravated_fine_multiplier_undetermined_iff` |
| 第 115 条 | 本法行政处罚由应急管理部门和其他负有安全生产监督管理职责的部门按职责分工决定；关闭由县级以上人民政府决定，拘留由公安机关决定；民航、铁路、电力行业在第 95 条、第 110 条、第 114 条情形下也可以由主管的负有安全生产监督管理职责的部门处罚 | `general_penalty_authority_iff`、`closure_decision_authority_iff`、`detention_decision_authority_iff`、`sector_alternative_penalty_authority_iff` |
| 第 116 条 | 事故造成人员伤亡、他人财产损失的应依法赔偿；经法院采取执行措施后仍不能足额赔偿的应继续履行；行政罚款不替代民事赔偿，执行措施也不消灭未足额赔偿义务 | `accident_compensation_duty_iff`、`compensation_continues_after_enforcement_iff`、`administrative_fine_does_not_replace_compensation`、`enforcement_does_not_extinguish_unpaid_compensation` |
| 第 118 条 | 一般、较大、重大、特别重大事故的划分标准由国务院规定；在没有可核对标准时不能直接凭条文确定等级，留作未定 | `accident_grade_standard_authority_iff`、`accident_grade_known_iff`、`accident_grade_known_undetermined_iff` |

**规范边界与算例**：

- **第 114 条的区间端点。** 一般事故 100 万元和较大事故 100 万元都落在各自闭区间内，较大事故 200 万元和重大事故 200 万元也一样，因为条文使用"以上、以下"含本数。模型只把金额与已知事故等级核验，不把端点的重合当成等级认定规则；事故属于哪一等级仍依照第 118 条由国务院标准判断。
- **加重处罚不是自动适用。** 第 114 条第 2 款要求情节特别严重、影响特别恶劣同时具备，并且使用"可以"；模型只核验条件是否具备和二倍至五倍的闭区间。基数 100 万元时，200 万元和 500 万元都合法，199.999999 万元和 500.000001 万元超出范围；零基数时不能推出加重金额，全称定理对此给出未定结论。
- **按日连续处罚的前提。** 第 112 条三个条件缺一不可，且起算点是作出责令改正之日的次日；模型只核验适用条件和"原数额 × 天数"的算术关系，不把天数换算成具体日历日期。
- **第 24 条由已有模块承接。** 矿山、金属冶炼、建筑施工、运输和危险物品相关单位不论人数都要设机构或者配专职人员；其他单位从业人员超过一百人的必须设机构或者配专职人员，一百人以下的（含一百人）可以配专职或者兼职人员。相关模型与全称定理见 `CnLaw.Semantics.Social.CareAndAccess.Work` 的 `SafetyStaff.staffing`、`part_time_only`、`notification_subset`、`hundred_and_transport`，本模块只导入并复用，不再维护第二套第 24 条模型。
- **未展开的事项。** 事故等级划分的人数、金额标准由国务院规定；"情节严重""情节特别严重、影响特别恶劣"等评价、责令限期改正期限、吊销证照的部门分工、生产安全事故的报告层级细则、刑事责任与治安管理处罚程序均未在本模块固化。本模块覆盖 14 条，不代替整部《安全生产法》的全部规范。模块另以 `all_source_article_positions_match` 核对 21 个法源锚点的条号位置；31 条 NormVerify 投影逐条核对实际抽取记录，未抽取的上游分项保持未覆盖。
