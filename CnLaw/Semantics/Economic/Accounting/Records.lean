import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 会计法 · 核算链条、内部监督与责任梯度

cn_05_004，2024年6月28日修正，2024年7月1日施行。正文使用仓库全国语料
`lexifina/china-law@8cfb75cf` 的《会计法》，版别身份见 `family`。

本专题只做三件事：把第13、14、15、20条的单向证据链核成可判定的输入约束；
把第25条与第35条第2款区分成开放列举与封闭列举；把第40、41、42条的数额阶梯
按元对齐，核出第41条与第42条共用二十万起点、第40条与第41条之间留有空档、
倍数罚可突破定额上限。
不评价个案是否构成违法，不定罪，不决定罚款。
-/
namespace CnLaw.Semantics.AccountingRecords
open CnLaw CnLaw.Organization

inductive Revision where
  | v2024
  deriving DecidableEq, Repr

@[legal_auxiliary "全国目录固定正文摘要，不替代逐条核对"]
def edition : Edition.Version :=
  ⟨"cn_05_004", "lexifina/china-law@8cfb75cf/法律/会计法",
   "08ee07ff995a8d9d3c22b7ebac60ba9bda44c59f58186b3b5b8100b70bc60dfe", 20240701, none⟩

@[legal_edition_family] def family : Edition.Family Revision :=
  let r : Edition.Reference := ⟨edition.instrument, "2024-07-01"⟩
  ⟨r.instrument, [(.v2024, ⟨r, "中华人民共和国会计法"⟩)], by decide, by decide,
   by decide, by decide, [(.v2024, ⟨r, edition⟩)]⟩

/-! ## 第11条：会计年度是单值约束 -/

@[legal_source] def art11p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 11 "1"
  quotation := "会计年度自公历1月1日起至12月31日止。"

/-- 起、止两端口径分别核验，第三个参数留给「行业另有规定」的主张：
本条没有这样的口子，因此它不改变结论。 -/
@[legal_model] def fiscalYear : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art11p1
     methods := [.literal]
     conclusion := "会计年度固定为公历1月1日至12月31日；本条未授权任何行业或单位另定起止。"
     scopeNote := "只核验会计年度起止，不涉及纳税年度、财政年度或会计分期假设。"
     externalFacts := ["主张的会计年度起月是否为1月、止月是否为12月、是否存在行业另行规定。"] },
   fun starts ends _ => starts.and ends⟩

theorem fiscal_year_iff (s e x : FactStatus) :
    fiscalYear.expected s e x = .established ↔ s = .established ∧ e = .established := by
  cases s <;> cases e <;> cases x <;> decide

/-- 「行业特殊另行规定」在本条不产生第二个可选年度。 -/
theorem fiscal_year_has_no_sector_override (s e x y : FactStatus) :
    fiscalYear.expected s e x = fiscalYear.expected s e y := rfl

/-! ## 第12条：记账本位币可选，编报货币不可选 -/

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive CurrencyChoice where
  | renminbi
  | singleForeign
  | severalForeign
  deriving DecidableEq, Repr

@[legal_source] def art12p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 12 "1"
  quotation := "会计核算以人民币为记账本位币。"

@[legal_source] def art12p2 : LawSource.SourceText where
  provision := .fromFamily family .v2024 12 "2"
  quotation := "业务收支以人民币以外的货币为主的单位，可以选定其中一种货币作为记账本位币，但是编报的财务会计报告应当折算为人民币。"

/-- 第二个参数是「业务收支以人民币以外的货币为主」这一外部事实。 -/
@[legal_model] def bookCurrency : LegalModel (CurrencyChoice → FactStatus → FactStatus) :=
  ⟨{ source := art12p2
     supporting := [⟨art12p1, .relatedProvision, "第1款给出人民币的默认地位。"⟩]
     methods := [.literal]
     conclusion := "外币记账须以人民币以外的货币为主，并只能选定其中一种；选两种即违反第2款。"
     scopeNote := "只核验记账本位币的选择，不核验折算汇率与折算差额的处理。"
     externalFacts := ["业务收支是否以人民币以外的货币为主、实际选定的记账本位币种类。"] },
   fun choice dominant =>
     match choice with
     | .renminbi => .established
     | .singleForeign => dominant
     | .severalForeign => .negated⟩

theorem only_one_functional_currency (d : FactStatus) :
    bookCurrency.expected .severalForeign d = .negated := rfl

@[legal_model] def reportingCurrency : LegalModel (CurrencyChoice → FactStatus) :=
  ⟨{ source := art12p2
     methods := [.literal]
     conclusion := "编报的财务会计报告一律折算为人民币，记账本位币的选择不改变编报货币。"
     scopeNote := "只核验编报货币，不核验折算过程是否合规。"
     externalFacts := ["编报的财务会计报告实际使用的货币。"] },
   fun _ => .established⟩

theorem reporting_currency_always_renminbi (c : CurrencyChoice) :
    reportingCurrency.expected c = .established := rfl

/-! ## 第13、14、15、20条：单向证据链 -/

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive DocStage where
  | businessEvent
  | sourceVoucher
  | bookEntry
  | report
  deriving DecidableEq, Repr

@[legal_source] def art14p5 : LawSource.SourceText where
  provision := .fromFamily family .v2024 14 "5"
  quotation := "记账凭证应当根据经过审核的原始凭证及有关资料编制。"

@[legal_source] def art15p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 15 "1"
  quotation := "会计账簿登记，必须以经过审核的会计凭证为依据，并符合有关法律、行政法规和国家统一的会计制度的规定。"

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 20 "1"
  quotation := "财务会计报告应当根据经过审核的会计账簿记录和有关资料编制，并符合本法和国家统一的会计制度关于财务会计报告的编制要求、提供对象和提供期限的规定；其他法律、行政法规另有规定的，从其规定。"

/-- 第二个参数是「该环节的输入已经审核」。经济业务事项是链条起点，本身没有上游审核要求。 -/
@[legal_model] def auditedInput : LegalModel (DocStage → FactStatus → FactStatus) :=
  ⟨{ source := art14p5
     supporting := [⟨art15p1, .relatedProvision, "账簿登记的输入是会计凭证。"⟩,
                    ⟨art20p1, .relatedProvision, "报告的输入是会计账簿记录。"⟩]
     methods := [.literal, .systematic]
     conclusion := "经济业务事项之后的三个环节都以未经审核的输入为违反：记账凭证要审核过的原始凭证，账簿要审核过的凭证，报告要审核过的账簿记录。"
     scopeNote := "只核验输入是否经过审核，不核验审核本身是否尽职，也不核验报告的提供期限。"
     externalFacts := ["链条环节的实际先后、各环节输入是否经过审核。"] },
   fun stage audited =>
     match stage with
     | .businessEvent => .established
     | .sourceVoucher => audited
     | .bookEntry => audited
     | .report => audited⟩

theorem event_starts_the_chain : auditedInput.expected .businessEvent .negated = .established := rfl

theorem report_needs_audited_ledger :
    auditedInput.expected .report .negated = .negated := rfl

theorem every_downstream_stage_needs_audit (s : DocStage) :
    auditedInput.expected s .negated = .negated ↔
      s = .sourceVoucher ∨ s = .bookEntry ∨ s = .report := by
  cases s <;> decide

/-! ## 第14条第4款：金额错误只能重开 -/

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive VoucherError where
  | amount
  | other
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive VoucherFix where
  | reissue
  | correctWithSeal
  deriving DecidableEq, Repr

@[legal_source] def art14p4 : LawSource.SourceText where
  provision := .fromFamily family .v2024 14 "4"
  quotation := "原始凭证有错误的，应当由出具单位重开或者更正，更正处应当加盖出具单位印章。原始凭证金额有错误的，应当由出具单位重开，不得在原始凭证上更正。"

/-- 两种错误分开核验：金额错误只有重开一条路，其他错误可以重开或更正盖章。 -/
@[legal_model] def voucherCorrection : LegalModel (VoucherError → VoucherFix → FactStatus) :=
  ⟨{ source := art14p4
     methods := [.literal]
     conclusion := "金额错误必须在原件外重开，不得在原始凭证上更正；非金额错误可重开或更正并加盖单位印章。"
     scopeNote := "只核验更正方式，不核验出错原因、责任或是否另行追责。"
     externalFacts := ["错误是否涉及金额、实际采用的更正方式。"] },
   fun error fix =>
     match error, fix with
     | .amount, .reissue => .established
     | .amount, .correctWithSeal => .negated
     | .other, _ => .established⟩

theorem amount_error_must_be_reissued :
    voucherCorrection.expected .amount .correctWithSeal = .negated := rfl

theorem other_error_may_be_corrected :
    voucherCorrection.expected .other .correctWithSeal = .established := rfl

/-! ## 第21条：总会计师只多一个签署人 -/

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 21 "1"
  quotation := "财务会计报告应当由单位负责人和主管会计工作的负责人、会计机构负责人（会计主管人员）签名并盖章；设置总会计师的单位，还须由总会计师签名并盖章。"

/-- 参数是「本单位设置总会计师」这一组织事实。 -/
@[legal_model] def requiredSigners : LegalModel (FactStatus → Nat) :=
  ⟨{ source := art21p1
     methods := [.literal]
     conclusion := "财务会计报告的签署人是单位负责人、主管会计工作的负责人、会计机构负责人三人；设置总会计师的单位再加一人。"
     scopeNote := "只核验签署人人数，不核验签名盖章的真实性，也不核验谁实际代签。"
     externalFacts := ["是否设置总会计师。"] },
   fun chief => match chief with
     | .established => 4
     | _ => 3⟩

theorem base_signers_are_three : requiredSigners.expected .negated = 3 := rfl

theorem chief_accountant_adds_exactly_one (c : FactStatus) :
    requiredSigners.expected .established = requiredSigners.expected c + 1 ∨
      requiredSigners.expected c ≠ 3 := by
  cases c <;> decide

/-! ## 第22条：中文是必需要素 -/

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive Script where
  | chinese
  | chineseAndMinority
  | chineseAndForeign
  | minorityOnly
  | foreignOnly
  deriving DecidableEq, Repr

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 22 "1"
  quotation := "会计记录的文字应当使用中文。在民族自治地方，会计记录可以同时使用当地通用的一种民族文字。在中华人民共和国境内的外商投资企业、外国企业和其他外国组织的会计记录可以同时使用一种外国文字。"

/-- 民族文字、外国文字都只能「同时使用」，不能替代中文。 -/
@[legal_model] def scriptRule : LegalModel (Script → FactStatus) :=
  ⟨{ source := art22p1
     methods := [.literal]
     conclusion := "中文是会计记录的必需要素；民族文字与外国文字只是可以同时使用，单独使用即为违反。"
     scopeNote := "只核验文字组合，不核验翻译准确性或记账凭证的语种。"
     externalFacts := ["会计记录实际使用的文字组合。"] },
   fun script =>
     match script with
     | .chinese => .established
     | .chineseAndMinority => .established
     | .chineseAndForeign => .established
     | .minorityOnly => .negated
     | .foreignOnly => .negated⟩

theorem minority_alone_is_not_enough : scriptRule.expected .minorityOnly = .negated := rfl

theorem foreign_alone_is_not_enough : scriptRule.expected .foreignOnly = .negated := rfl

theorem chinese_is_always_required (s : Script) :
    scriptRule.expected s = .established ↔
      s = .chinese ∨ s = .chineseAndMinority ∨ s = .chineseAndForeign := by
  cases s <;> decide

/-! ## 第25条与第35条第2款：开放列举对封闭列举 -/

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive ControlItem where
  | separationOfDuties
  | majorDecisions
  | propertyInventory
  | internalAudit
  | treasuryOther
  deriving DecidableEq, Repr

@[legal_source] def art25p2 : LawSource.SourceText where
  provision := .fromFamily family .v2024 25 "2"
  quotation := "单位内部会计监督制度应当符合下列要求：（一）记账人员与经济业务事项和会计事项的审批人员、经办人员、财物保管人员的职责权限应当明确，并相互分离、相互制约；（二）重大对外投资、资产处置、资金调度和其他重要经济业务事项的决策和执行的相互监督、相互制约程序应当明确；（三）财产清查的范围、期限和组织程序应当明确；（四）对会计资料定期进行内部审计的办法和程序应当明确；（五）国务院财政部门规定的其他要求。"

/-- `.established` 表示本条已明确列举，`.undetermined` 表示留给国务院财政部门补充，
因此第五项之后不能推出「只有这五项」。 -/
@[legal_model] def controlEnumerated : LegalModel (ControlItem → FactStatus) :=
  ⟨{ source := art25p2
     methods := [.literal]
     conclusion := "内部会计监督制度的前四项由本条列举，第五项是国务院财政部门的兜底要求，本条不封闭。"
     scopeNote := "只核验列举结构，不核验某个单位的制度内容是否满足任一项。"
     externalFacts := ["被主张的内部监督要求是否属于本条前四项。"] },
   fun item =>
     match item with
     | .treasuryOther => .undetermined
     | _ => .established⟩

theorem internal_control_list_is_open :
    controlEnumerated.expected .treasuryOther = .undetermined := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive CashierPost where
  | review
  | archive
  | incomeLedger
  | expenseLedger
  | costLedger
  | claimDebtLedger
  deriving DecidableEq, Repr

@[legal_source] def art35p2 : LawSource.SourceText where
  provision := .fromFamily family .v2024 35 "2"
  quotation := "出纳人员不得兼任稽核、会计档案保管和收入、支出、费用、债权债务账目的登记工作。"

/-- 六项逐一否定，且没有「等」字：清单之外不能由本款推出禁止。 -/
@[legal_model] def cashierMayHold : LegalModel (CashierPost → FactStatus) :=
  ⟨{ source := art35p2
     methods := [.literal]
     conclusion := "出纳人员不得兼任稽核、会计档案保管以及收入、支出、费用、债权债务账目登记；六项是封闭列举，无兜底项。"
     scopeNote := "只核验本款禁止的兼任，不核验一人多岗在别的条文或内部控制制度下的其他限制。"
     externalFacts := ["出纳人员实际兼任的岗位。"] },
   fun _ => .negated⟩

theorem cashier_ban_covers_every_listed_post (p : CashierPost) :
    cashierMayHold.expected p = .negated := by
  cases p <;> rfl

/-! ## 第36、38、40条：资格析取与两种禁业 -/

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive Credential where
  | title
  | threeYears
  | neither
  deriving DecidableEq, Repr

@[legal_source] def art36p2 : LawSource.SourceText where
  provision := .fromFamily family .v2024 36 "1"
  quotation := "会计人员应当具备从事会计工作所需要的专业能力。担任单位会计机构负责人（会计主管人员）的，还应当具备会计师以上专业技术职务资格或者从事会计工作三年以上经历。"

/-- 第二档之外还有「都不满足」，此时不得担任会计机构负责人。 -/
@[legal_model] def qualifiesAsHead : LegalModel (Credential → FactStatus) :=
  ⟨{ source := art36p2
     methods := [.literal]
     conclusion := "会计机构负责人的资格是析取关系：会计师以上职称或者三年以上经历，满足其一即可。"
     scopeNote := "只核验两档资格的析取，不核验职称评审或工作年限的证据。"
     externalFacts := ["是否具备会计师以上专业技术职务资格、是否从事会计工作满三年。"] },
   fun credential =>
     match credential with
     | .title => .established
     | .threeYears => .established
     | .neither => .negated⟩

theorem qualification_is_a_disjunction (c : Credential) :
    qualifiesAsHead.expected c = .established ↔ c = .title ∨ c = .threeYears := by
  cases c <;> decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive BarDuration where
  | lifetime
  | fiveYears
  | none
  deriving DecidableEq, Repr

@[legal_source] def art38p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 38 "1"
  quotation := "因有提供虚假财务会计报告，做假账，隐匿或者故意销毁会计凭证、会计账簿、财务会计报告，贪污，挪用公款，职务侵占等与会计职务有关的违法行为被依法追究刑事责任的人员，不得再从事会计工作。"

@[legal_source] def art40p3 : LawSource.SourceText where
  provision := .fromFamily family .v2024 40 "3"
  quotation := "会计人员有第一款所列行为之一，情节严重的，五年内不得从事会计工作。"

/-- 两个触发条件分开：刑事责任对应终身，情节严重对应五年，后者不覆盖前者。 -/
@[legal_model] def disbarment : LegalModel (FactStatus → FactStatus → BarDuration) :=
  ⟨{ source := art38p1
     supporting := [⟨art40p3, .relatedProvision, "第40条第3款另设五年禁业。"⟩]
     methods := [.literal, .systematic]
     conclusion := "被追究刑事责任的是终身禁业；仅情节严重而未追究刑事责任的，是五年禁业。两种禁业由不同条款触发。"
     scopeNote := "只核验禁业期限的触发条件，不判断行为是否构成犯罪或情节是否严重。"
     externalFacts := ["是否被依法追究刑事责任、是否情节严重。"] },
   fun criminal serious =>
     match criminal with
     | .established => .lifetime
     | _ =>
       match serious with
       | .established => .fiveYears
       | _ => .none⟩

theorem criminal_conviction_bars_permanently :
    disbarment.expected .established .negated = .lifetime := rfl

theorem serious_violation_bars_five_years :
    disbarment.expected .negated .established = .fiveYears := rfl

theorem lifetime_does_not_collapse_to_five_years :
    disbarment.expected .established .established = .lifetime := rfl

/-! ## 第40、41、42条：数额阶梯（单位：元） -/

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"] inductive PenaltyBand where
  | art40Unit
  | art40Person
  | art41UnitFixed
  | art41Person
  | art42Unit
  | art42UnitSerious
  deriving DecidableEq, Repr

@[legal_source] def art40p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 40 "1"
  quotation := "违反本法规定，有下列行为之一的，由县级以上人民政府财政部门责令限期改正，可以对单位并处三千元以上五万元以下的罚款；对其直接负责的主管人员和其他直接责任人员，可以处二千元以上二万元以下的罚款；属于国家工作人员的，还应当由其所在单位或者有关单位依法给予行政处分：（一）不依法设置会计账簿的；（二）私设会计账簿的；（三）未按照规定填制、取得原始凭证或者填制、取得的原始凭证不符合规定的；（四）以未经审核的会计凭证为依据登记会计账簿或者登记会计账簿不符合规定的；（五）随意变更会计处理方法的；（六）向不同的会计资料使用者提供的财务会计报告编制依据不一致的；（七）未按照规定使用会计记录文字或者记账本位币的；（八）未按照规定保管会计资料，致使会计资料毁损、灭失的；（九）未按照规定建立并实施单位内部会计监督制度或者拒绝依法实施的监督或者不如实提供有关会计资料及有关情况的；（十）任用会计人员不符合本法规定的。"

@[legal_source] def art41p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 41 "1"
  quotation := "伪造、变造会计凭证、会计账簿，编制虚假财务会计报告，隐匿或者故意销毁依法应当保存的会计凭证、会计账簿、财务会计报告的，由县级以上人民政府财政部门予以通报，没收违法所得，违法所得二十万元以上的，并处违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足二十万元的，并处二十万元以上二百万元以下的罚款；对其直接负责的主管人员和其他直接责任人员，处十万元以上五十万元以下的罚款，属于国家工作人员的，还应当由其所在单位或者有关单位依法给予撤职直至开除的行政处分。"

@[legal_source] def art42p1 : LawSource.SourceText where
  provision := .fromFamily family .v2024 42 "1"
  quotation := "授意、指使、强令会计机构、会计人员及其他人员伪造、变造会计凭证、会计账簿，编制虚假财务会计报告或者隐匿、故意销毁依法应当保存的会计凭证、会计账簿、财务会计报告的，由县级以上人民政府财政部门对违法行为人处以二十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款；属于国家工作人员的，还应当由其所在单位或者有关单位依法给予降级、撤职、开除的行政处分。"

/-- 第40条第1款单位三千元至五万元、个人二千元至二万元；第41条定额二十万至
二百万、倍数一倍至十倍；第42条二十万至五百万。金额一律换算为元。 -/
@[legal_model] def bandRange : LegalModel (PenaltyBand → Nat × Nat) :=
  ⟨{ source := art41p1
     supporting := [⟨art40p1, .relatedProvision, "第40条第1款的单位与个人档。"⟩,
                    ⟨art42p1, .relatedProvision, "第42条的授意指使档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第41条定额与第42条共用二十万元起点，第42条的一般档与严重档在百万元处接续；第40条第1款的上限五万（单位）、二万（个人）与第41条之间都留有空档。"
     scopeNote := "只把条文数额并列比较，不决定应当适用哪一档，也不计算具体案件的罚款。"
     externalFacts := ["实际适用的条款与档次、违法所得数额。"] },
   fun band =>
     match band with
     | .art40Unit => (3000, 50000)
     | .art40Person => (2000, 20000)
     | .art41UnitFixed => (200000, 2000000)
     | .art41Person => (100000, 500000)
     | .art42Unit => (200000, 1000000)
     | .art42UnitSerious => (1000000, 5000000)⟩

theorem art40_unit_cap_is_below_art41_floor :
    (bandRange.expected .art40Unit).2 < (bandRange.expected .art41UnitFixed).1 := by
  decide

theorem art41_and_art42_share_the_same_floor :
    (bandRange.expected .art41UnitFixed).1 = (bandRange.expected .art42Unit).1 := by
  decide

theorem individual_bands_are_disjoint :
    (bandRange.expected .art40Person).2 < (bandRange.expected .art41Person).1 := by
  decide

theorem art42_bands_are_contiguous :
    (bandRange.expected .art42Unit).2 = (bandRange.expected .art42UnitSerious).1 := by
  decide

theorem tenfold_multiple_can_exceed_the_fixed_cap :
    (bandRange.expected .art41UnitFixed).2 < (1000000 * 10) := by
  decide

end CnLaw.Semantics.AccountingRecords