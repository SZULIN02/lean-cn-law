## 会计法核算链条、内部监督与责任梯度（`CnLaw/Semantics/Economic/Accounting/Records.lean`）

[形式化模型](../../../CnLaw/Semantics/Economic/Accounting/Records.lean)

本专题依据《中华人民共和国会计法》（2024 年 7 月 1 日施行，`cn_05_004`）第 11、12、14、15、20、21、22、25、35、36、38、40、41、42 条，把「账怎么做」「证据链怎么走」「内部怎么防」「谁能做账」「罚到什么程度」分开建。25 条公开定理由 Lean 4.36.0 内核编译，不依赖任何公理。金额以人民币元为整数单位，档位关系用 `Nat` 不等式表达，能算的地方直接算。

| 条文 | 待澄清之处 | 核心定理 |
|---|---|---|
| 第 11 条 | 会计年度是单值约束，条文没有「因行业特殊可以另行规定」的例外；模型把这一主张做成第三个参数，并证明它不改变结论 | `fiscal_year_iff`、`fiscal_year_has_no_sector_override` |
| 第 12 条 | 外币记账须「以人民币以外的货币为主」，且只能选定其中一种；编报货币恒为人民币，与记账本位币的选择无关 | `only_one_functional_currency`、`reporting_currency_always_renminbi` |
| 第 14、15、20 条 | 链条上除起点外，三个下游环节都以「输入未经审核」为违反；起点本身没有上游审核要求 | `event_starts_the_chain`、`report_needs_audited_ledger`、`every_downstream_stage_needs_audit` |
| 第 14 条第 4 款 | 金额错误只有重开一条路，不得在原件上更正；非金额错误可重开或更正并加盖单位印章 | `amount_error_must_be_reissued`、`other_error_may_be_corrected` |
| 第 21 条 | 签署人基数是三人（单位负责人、主管会计工作的负责人、会计机构负责人）；设置总会计师的单位只多一人 | `base_signers_are_three`、`chief_accountant_adds_exactly_one` |
| 第 22 条 | 中文是会计记录的必需要素；民族文字、外国文字都只是「可以同时使用」 | `minority_alone_is_not_enough`、`foreign_alone_is_not_enough`、`chinese_is_always_required` |
| 第 25 条 | 五项要求中第五项是兜底，因此是开放列举，不能反推「只有五项」 | `internal_control_list_is_open` |
| 第 35 条第 2 款 | 出纳兼任禁止是六项封闭列举，无「等」字，清单外不能由本款推出禁止 | `cashier_ban_covers_every_listed_post` |
| 第 36 条 | 会计机构负责人资格是「会计师以上职称」或者「三年以上经历」，析取而非合取 | `qualification_is_a_disjunction` |
| 第 38 条与第 40 条第 3 款 | 两种禁业各走各的触发条件：刑事责任对应终身，情节严重对应五年；「情节严重」不能把终身覆盖成五年 | `criminal_conviction_bars_permanently`、`serious_violation_bars_five_years`、`lifetime_does_not_collapse_to_five_years` |
| 第 40、41、42 条 | 三个罚款阶梯按元对齐后的接续与空档（见下） | `art40_unit_cap_is_below_art41_floor`、`art41_and_art42_share_the_same_floor`、`individual_bands_are_disjoint`、`art42_bands_are_contiguous`、`tenfold_multiple_can_exceed_the_fixed_cap` |

**规范边界与算例**：

- **单位档在第二段断了一次。** 第 40 条第 1 款单位上限五万元，第 41 条定额下限二十万元，中间十五万元没有对应档次；个人档同样断开：两万元到十万元之间空着。模型把这两点写成可复算的不等式（`art40_unit_cap_is_below_art41_floor`、`individual_bands_are_disjoint`），不是解释性论断。
- **第 41 条与第 42 条共用起点。** 两条的下限都是二十万元（`art41_and_art42_share_the_same_floor`）；第 42 条内部一般档与严重档在一百万元处接续（`art42_bands_are_contiguous`）。
- **倍数罚的溢出。** 违法所得二十万元以上走一倍到十倍，违法所得一百万元时的十倍是一千万元，高于第二百万元的定额上限（`tenfold_multiple_can_exceed_the_fixed_cap`）。第 41 条的定额上限不是全条的实际天花板。
- **建模边界。** 第 25 条第（五）项、第 40 条第 1 款的十项行为、第 41 条的「予以通报」「没收违法所得」以及各条的行政处分都不在本模块内；模型只固化金额档位与列举结构，不判断个案是否落入某一档。第 14 条第 2 款「及时送交」、第 27 条「立即报告」这类时限没有量化天数，模型不擅自填充。
- **版本。** 条文定位统一走 `family` 的 `2024-07-01` 版别键，引文与全国语料 `lexifina/china-law@8cfb75cf` 的《会计法》一致；旧版条文不倒推。