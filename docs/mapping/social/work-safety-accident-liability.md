## 安全生产责任、事故报告与分级处罚（`CnLaw/Semantics/Social/WorkSafety/AccidentLiability.lean`）

[形式化模型](../../../CnLaw/Semantics/Social/WorkSafety/AccidentLiability.lean)

本专题依据《中华人民共和国安全生产法》（2021 年 9 月 1 日施行，`cn_06_016`）第 5 条、第 24 条、第 50 条、第 83 条、第 84 条、第 86 条、第 95 条、第 96 条、第 110 条、第 112 条、第 113 条、第 114 条、第 115 条、第 116 条、第 118 条，把"谁负责""怎么报告和整改""罚多少""谁能处罚""赔不赔"分开建。模块共 962 行、84 条公开定理，含 36 个 `@[legal_model]`、21 个 `@[legal_source]` 和 13 个 `@[legal_auxiliary]` 枚举；金额以人民币分为整数单位，罚款比例以整数百分数表示。没有在本模块展开的条文和程序仍留在本专题范围之外。

| 条文 | 待澄清之处 | 核心定理 |
|---|---|---|
| 第 5 条 | 主要负责人是安全生产第一责任人，对本单位安全生产工作全面负责；其他负责人不是第一责任人，只对职责范围内的安全生产工作负责 | `principal_is_first_responsible`、`other_responsible_not_first`、`other_responsible_within_scope`、`other_responsible_outside_scope` |
| 第 24 条 | 矿山、金属冶炼、建筑施工、运输和危险物品相关单位不论人数都要设机构或者配专职人员；其他单位以一百人为界，一百人以下可以配专职或者兼职，一百人以上必须设机构或者配专职人员。一百人含本数 | `staffing_threshold_100_vs_101`、`hazardous_storage_needs_full_time_staff`、`other_unit_100_no_full_time_requirement`、`other_unit_101_needs_full_time_staff`、`other_unit_100_may_choose_part_time`、`special_industry_no_part_time_option` |
| 第 50 条 | 事故发生时主要负责人应立即组织抢救；事故调查处理期间不得擅离职守，经批准离开不属于擅离职守 | `head_must_rescue_immediately`、`refusal_or_delay_violates_rescue_duty`、`head_must_stay_during_investigation`、`leaving_post_without_authorization_prohibited` |
| 第 83 条 | 现场人员应立即报告本单位负责人；单位负责人应立即如实报告监管部门，不得隐瞒不报、谎报、迟报，也不得故意破坏事故现场、毁灭有关证据 | `scene_personnel_must_report_after_accident`、`unit_head_must_report_immediately_and_truthfully`、`concealment_violates_report_duty`、`false_report_violates_report_duty`、`late_report_violates_report_duty`、`destroying_evidence_violates_site_duty` |
| 第 84 条 | 负有安全生产监督管理职责的部门接到事故报告后应立即上报；部门和有关地方人民政府都不得隐瞒不报、谎报或者迟报 | `both_department_and_government_bound_by_report_prohibition` |
| 第 86 条 | 事故发生单位应及时全面落实整改措施；负责事故调查处理的国务院有关部门和地方人民政府应在批复事故调查报告后一年内组织评估并及时向社会公开。尚未批复时一年期限尚未起算，留作未定 | `accident_unit_must_rectify`、`timely_public_evaluation_complies`、`late_evaluation_breaches_deadline`、`evaluation_without_public_disclosure_breaches`、`evaluation_before_approval_left_open` |
| 第 95 条 | 主要负责人未履行职责导致事故的，按一般、较大、重大、特别重大事故分别处上一年年收入 40%、60%、80%、100% 的罚款 | `all_principal_fine_rates`、`general_accident_principal_fine_40`、`larger_accident_principal_fine_60`、`major_accident_principal_fine_80`、`especially_major_accident_principal_fine_100`、`principal_fine_rate_mismatch_rejected` |
| 第 96 条 | 其他负责人和安全生产管理人员未履行职责的，处 1 万元至 3 万元罚款；导致事故的，暂停或者吊销相关资格，并处上一年年收入 20% 至 50% 的罚款。两个区间均含端点 | `other_personnel_base_fine_range_edges`、`other_personnel_accident_fine_range_edges`、`other_personnel_accident_triggers_qualification_sanction`、`other_personnel_no_accident_no_qualification_sanction` |
| 第 110 条 | 主要负责人不立即抢救、调查期间擅离职守或者逃匿的，以及隐瞒不报、谎报、迟报事故的，均按本条第 1 款处罚；罚款幅度为上一年年收入 60% 至 100%。拘留句只针对逃匿，拘留不超过 15 日，15 日含本数 | `all_article110_misconduct_subject_to_penalty`、`only_fleeing_triggers_detention`、`misconduct_fine_60_to_100`、`detention_up_to_15_days_allowed`、`detention_16_days_rejected`、`concealment_punished_as_article110_paragraph1` |
| 第 112 条 | 按日连续处罚要求被责令改正、受到罚款处罚、拒不改正三个条件同时成立；总额等于原处罚数额乘连续处罚天数。零基数不代入乘法，留作未定 | `continuous_fine_requires_all_three_conditions`、`continuous_fine_not_applicable_without_refusal`、`continuous_fine_not_applicable_without_fine`、`continuous_fine_three_days_triple`、`continuous_fine_wrong_multiple_rejected`、`continuous_fine_zero_base_left_open` |
| 第 113 条 | 四项关闭情形均触发关闭提请、吊销证照和五年内不得担任任何生产经营单位主要负责人；情节严重的，终身不得担任本行业主要负责人。第（一）项门槛为一百八十日内三次或者一年内四次受到本法规定的行政处罚 | `all_closure_triggers_require_closure`、`closure_trigger_carries_five_year_ban`、`repeat_penalty_threshold_three_in_180`、`repeat_penalty_threshold_four_in_year`、`repeat_penalty_below_both_thresholds`、`serious_case_lifetime_ban`、`ordinary_case_not_lifetime_ban` |
| 第 114 条 | 事故单位罚款区间：一般事故 30 万元至 100 万元，较大事故 100 万元至 200 万元，重大事故 200 万元至 1000 万元，特别重大事故 1000 万元至 2000 万元；相邻区间共享端点。情节特别严重、影响特别恶劣的，可按第 1 款数额的 2 倍至 5 倍罚款，均为可以而非必须 | `general_accident_unit_fine_band_edges`、`larger_and_major_accident_fine_band_edges`、`especially_major_accident_fine_band_edges`、`adjacent_accident_fine_bands_share_endpoints`、`aggravated_fine_lower_and_upper_edges`、`aggravated_fine_zero_base_left_open` |
| 第 115 条 | 本法行政处罚由应急管理部门和其他负有安全生产监督管理职责的部门按职责分工决定；关闭由县级以上人民政府决定，拘留由公安机关决定；民航、铁路、电力行业在第 95 条、第 110 条、第 114 条情形下也可以由主管的负有安全生产监督管理职责的部门处罚 | `general_authority_excludes_closure_and_detention_decisions`、`closure_decided_by_county_or_above_government`、`detention_decided_by_public_security`、`civil_aviation_rail_power_have_alternative_authority`、`other_sector_lacks_alternative_authority`、`alternative_authority_only_for_95_110_114` |
| 第 116 条 | 事故造成人员伤亡、他人财产损失的应依法赔偿；经法院采取执行措施后仍不能足额赔偿的应继续履行；行政罚款不替代民事赔偿，执行措施也不消灭未足额赔偿义务 | `accident_loss_triggers_compensation`、`no_loss_no_compensation_duty`、`compensation_continues_after_enforcement`、`administrative_fine_does_not_replace_compensation`、`enforcement_does_not_extinguish_unpaid_compensation` |
| 第 118 条 | 一般、较大、重大、特别重大事故的划分标准由国务院规定；在没有可核对标准时不能直接凭条文确定等级，留作未定 | `accident_grade_standard_delegated_to_state_council`、`without_state_council_standard_grade_left_open` |

**规范边界与算例**：

- **第 114 条的区间端点。** 一般事故 100 万元、较大事故 100 万元都落在各自闭区间内，较大事故 100 万元和重大事故 100 万元也一样，因为条文使用"以上、以下"含本数。模型只把金额与已知事故等级核验，不把端点的重合当成等级认定规则；事故属于哪一等级仍依照第 118 条由国务院标准判断。
- **加重处罚不是自动适用。** 第 114 条第 2 款要求情节特别严重、影响特别恶劣同时具备，并且使用"可以"；模型只核验条件是否具备和二倍至五倍的闭区间。基数 100 万元时，200 万元和 500 万元都合法，199.999999 万元和 500.000001 万元超出范围；零基数时不能推出加重金额。
- **按日连续处罚的前提。** 第 112 条三个条件缺一不可，且起算点是作出责令改正之日的次日；模型只核验适用条件和"原数额 × 天数"的算术关系，不把天数换算成具体日历日期。
- **未展开的事项。** 事故等级划分的人数、金额标准由国务院规定；"情节严重""情节特别严重、影响特别恶劣"等评价、责令限期改正期限、吊销证照的部门分工、生产安全事故的报告层级细则、刑事责任与治安管理处罚程序均未在本模块固化。本模块覆盖 15 条，不代替整部《安全生产法》的全部规范。模块另以 `all_source_article_positions_match` 核对 21 个法源锚点的条号位置。
