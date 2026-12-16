---

## 票据法 · 追索权的成立、证明、通知与再追索

[《票据法》2004年8月28日修正本](https://www.nfra.gov.cn/cn/view/pages/ItemDetail.html?docId=879935)（`cn_03_009`）第61–72条。[模型与引文](../../../CnLaw/Semantics/CivilCommercial/NegotiableInstruments/Recourse.lean)位于 `CnLaw.Semantics.NegotiableInstruments.Recourse`。

| 条款 | 如何核对 | 公开定理 |
| --- | --- | --- |
| 第61条 | 到期被拒绝付款的，可对背书人、出票人及其他债务人追索；已获付款的不追索。到期前只有被拒绝承兑、承兑人或付款人死亡逃匿、被宣告破产或者被责令终止业务活动三类情形可以追索。 | `due_refusal_opens_recourse`、`pre_maturity_grounds_iff` |
| 第62条 | 持票人行使追索权应当提供被拒绝承兑或者被拒绝付款的证明；被拒绝时承兑人或付款人必须出具拒绝证明或者退票理由书，未出具的承担民事责任。 | `not_providing_proof_breaches_article62`、`missing_refusal_paper_triggers_civil_liability` |
| 第63条 | 因承兑人或付款人死亡、逃匿或者其他原因不能取得拒绝证明的，可以依法取得其他有关证明。 | `other_legal_proof_is_accepted` |
| 第64条 | 人民法院的破产司法文书、有关行政主管部门的处罚决定，具有拒绝证明的效力。 | `court_bankruptcy_document_has_refusal_proof_effect`、`administrative_termination_decision_has_refusal_proof_effect` |
| 第65条 | 不能出示拒绝证明、退票理由书或者未按期提供其他合法证明的，丧失对前手的追索权；承兑人或者付款人仍应当承担责任。 | `missing_proof_loses_prior_recourse`、`missing_proof_keeps_acceptor_and_payer_liable` |
| 第66条 | 收到拒绝证明之日起三日内书面通知前手，前手三日内通知再前手；逾期仍可追索，但延期通知造成的损失要赔，赔偿以汇票金额为限；按期按法定或者约定地址邮寄的视为已发出通知。 | `notice_within_three_days_iff`、`late_notice_does_not_bar_recourse`、`damages_never_exceed_bill_amount`、`mailed_in_time_to_proper_address_is_deemed_notice` |
| 第67条 | 第66条第1款的书面通知应当记明汇票主要记载事项，并说明该汇票已被退票。 | `notice_content_complete_iff` |
| 第68条 | 出票人、背书人、承兑人和保证人承担连带责任；持票人可以不按顺序对其中任何一人、数人或者全体追索；已追索部分债务人的，对其他债务人仍可追索；被追索人清偿后与持票人享有同一权利。 | `all_four_party_classes_are_jointly_liable`、`any_nonempty_scope_may_be_pursued`、`recourse_debtor_who_pays_enjoys_holders_rights` |
| 第69条 | 持票人为出票人的，对其前手无追索权；持票人为背书人的，对其后手无追索权。 | `only_drawer_prior_and_endorser_subsequent_are_barred` |
| 第70条 | 追索可以请求被拒绝付款的汇票金额、汇票金额的利息，以及取得拒绝证明和发出通知的费用。 | `recourse_claim_heads_are_all_available` |
| 第71条 | 再追索可以请求已经清偿的全部金额、该金额的利息和发出通知书的费用；第71条没有列取得拒绝证明的费用。 | `rerecourse_claim_heads_iff`、`rerecourse_starts_from_the_whole_paid_amount` |
| 第72条 | 被追索人依照第70、71条清偿债务后，其责任解除。 | `full_clearing_under_70_or_71_discharges_debtor` |

第66条的三日期限按收到次日起算的算术比较核对，起算日如何认定、期间如何顺延另查。第66条第3款只对按期按法定或者约定地址邮寄的情形认定视为发出通知，其他邮寄情形的效力保留待核，不因不符合本款而当然视为未发出。第71条的请求项目与第70条不同，取得拒绝证明的费用未列入再追索项目，但实际发生的费用能否依据其他规定请求不在本模型判断范围内。本模型不计算个案利息，也不评价追索在个案中是否成立。