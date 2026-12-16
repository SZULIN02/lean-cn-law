import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 票据法 · 追索权的成立、证明、通知与再追索

《中华人民共和国票据法》2004年8月28日修正施行（`cn_03_009`）第61–72条。

本专题把「什么时候可以追索」「拿什么证明」「多久通知」「追谁、谁被排除」
「能要多少钱」分开核验：第61–65条给出追索的入口与拒绝证明，第66–67条给出
三日通知、逾期后果与赔偿上限，第68–69条给出连带责任与身份限制，第70–72条
列出追索与再追索的金额项目并规定清偿后的责任解除。
不评价个案追索是否成立，也不计算个案利息。
-/
namespace CnLaw.Semantics.NegotiableInstruments.Recourse
open CnLaw CnLaw.Organization

/-! ## 第61条：到期拒付与到期前三种情形 -/

@[legal_source] def art61p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 61, "1"⟩
  quotation := "汇票到期被拒绝付款的，持票人可以对背书人、出票人以及汇票的其他债务人行使追索权。"

@[legal_source] def art61p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 61, "2"⟩
  quotation := "汇票到期日前，有下列情形之一的，持票人也可以行使追索权：（一）汇票被拒绝承兑的；（二）承兑人或者付款人死亡、逃匿的；（三）承兑人或者付款人被依法宣告破产的或者因违法被责令终止业务活动的。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive MaturityOutcome where
  | paid
  | refusedPayment
  | notPresented
  deriving DecidableEq, Repr

@[legal_model] def maturityRecourse : LegalModel (MaturityOutcome → FactStatus) :=
  ⟨{ source := art61p1
     methods := [.literal]
     conclusion := "汇票到期被拒绝付款的，持票人可以对背书人、出票人以及其他汇票债务人行使追索权；已经获得付款的不在此列。"
     scopeNote := "只核验到期后的追索入口；是否提示付款、拒付是否成立另查。"
     externalFacts := ["汇票是否到期，持票人是否提示付款，付款人是否拒绝付款。"] },
   fun o =>
     match o with
     | .refusedPayment => .established
     | .paid => .negated
     | .notPresented => .undetermined⟩

theorem due_refusal_opens_recourse :
    maturityRecourse.expected .refusedPayment = .established := rfl

theorem paid_bill_has_no_maturity_recourse :
    maturityRecourse.expected .paid = .negated := rfl

theorem unpresented_bill_stays_undetermined :
    maturityRecourse.expected .notPresented = .undetermined := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive PreMaturityGround where
  | refusedAcceptance
  | deathOrEscape
  | bankruptcyOrTermination
  | none
  deriving DecidableEq, Repr

@[legal_model] def preMaturityRecourse : LegalModel (PreMaturityGround → FactStatus) :=
  ⟨{ source := art61p2
     methods := [.literal]
     conclusion := "汇票到期日前，只有被拒绝承兑、承兑人或付款人死亡或逃匿、被依法宣告破产或因违法被责令终止业务活动三类情形，持票人可以行使追索权。"
     scopeNote := "只核验三项法定情形是否属于本条列举，不判断个案是否构成其中任一情形。"
     externalFacts := ["汇票到期日前是否被拒绝承兑、承兑人或付款人是否死亡或逃匿、是否被依法宣告破产或者被责令终止业务活动。"] },
   fun g =>
     match g with
     | .none => .negated
     | _ => .established⟩

theorem pre_maturity_grounds_iff (g : PreMaturityGround) :
    preMaturityRecourse.expected g = .established ↔
      g = .refusedAcceptance ∨ g = .deathOrEscape ∨ g = .bankruptcyOrTermination := by
  cases g <;> decide

theorem no_pre_maturity_ground_means_no_early_recourse :
    preMaturityRecourse.expected .none = .negated := rfl

/-! ## 第62条：持票人提供证明与承兑人、付款人出具凭证 -/

@[legal_source] def art62p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 62, "1"⟩
  quotation := "持票人行使追索权时，应当提供被拒绝承兑或者被拒绝付款的有关证明。"

@[legal_source] def art62p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 62, "2"⟩
  quotation := "持票人提示承兑或者提示付款被拒绝的，承兑人或者付款人必须出具拒绝证明，或者出具退票理由书。未出具拒绝证明或者退票理由书的，应当承担由此产生的民事责任。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive HolderProof where
  | provided
  | notProvided
  deriving DecidableEq, Repr

@[legal_model] def proofDuty : LegalModel (HolderProof → FactStatus) :=
  ⟨{ source := art62p1
     methods := [.literal]
     conclusion := "持票人行使追索权时应当提供被拒绝承兑或者被拒绝付款的有关证明；不能提供即不符合本条。"
     scopeNote := "只核验是否按本条提供证明；证明的效力和缺失的后果分别由第63至65条核验。"
     externalFacts := ["持票人行使追索权时是否提供有关证明。"] },
   fun p =>
     match p with
     | .provided => .established
     | .notProvided => .negated⟩

theorem providing_proof_satisfies_article62 :
    proofDuty.expected .provided = .established := rfl

theorem not_providing_proof_breaches_article62 :
    proofDuty.expected .notProvided = .negated := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive RefusalPaper where
  | refusalCertificate
  | refundReasonBook
  | none
  deriving DecidableEq, Repr

@[legal_model] def refusalPaperIssue : LegalModel (RefusalPaper → FactStatus) :=
  ⟨{ source := art62p2
     methods := [.literal]
     conclusion := "持票人提示承兑或者提示付款被拒绝的，承兑人或者付款人必须出具拒绝证明或者退票理由书。"
     scopeNote := "只核验是否出具两类书面凭证之一，不核验凭证内容是否属实。"
     externalFacts := ["提示承兑或提示付款是否被拒绝，承兑人或付款人是否出具拒绝证明或者退票理由书。"] },
   fun p =>
     match p with
     | .none => .negated
     | _ => .established⟩

theorem missing_refusal_paper_breaches_issuing_duty :
    refusalPaperIssue.expected .none = .negated := rfl

@[legal_model] def refusalPaperCivilLiability : LegalModel (RefusalPaper → FactStatus) :=
  ⟨{ source := art62p2
     methods := [.literal]
     conclusion := "未出具拒绝证明或者退票理由书的，应当承担由此产生的民事责任。"
     scopeNote := "只核验本条民事责任是否发生，不核定损失范围和责任形式。"
     externalFacts := ["是否未出具拒绝证明或者退票理由书，以及由此产生的损失。"] },
   fun p =>
     match p with
     | .none => .established
     | _ => .negated⟩

theorem missing_refusal_paper_triggers_civil_liability :
    refusalPaperCivilLiability.expected .none = .established := rfl

/-! ## 第63、64、65条：替代证明与缺失证明的后果 -/

@[legal_source] def art63p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 63, "1"⟩
  quotation := "持票人因承兑人或者付款人死亡、逃匿或者其他原因，不能取得拒绝证明的，可以依法取得其他有关证明。"

@[legal_source] def art64p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 64, "1"⟩
  quotation := "承兑人或者付款人被人民法院依法宣告破产的，人民法院的有关司法文书具有拒绝证明的效力。"

@[legal_source] def art64p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 64, "2"⟩
  quotation := "承兑人或者付款人因违法被责令终止业务活动的，有关行政主管部门的处罚决定具有拒绝证明的效力。"

@[legal_source] def art65p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 65, "1"⟩
  quotation := "持票人不能出示拒绝证明、退票理由书或者未按照规定期限提供其他合法证明的，丧失对其前手的追索权。但是，承兑人或者付款人仍应当对持票人承担责任。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ProofKind where
  | refusalCertificate
  | refundReasonBook
  | otherLegalProof
  | bankruptcyDocument
  | terminationDecision
  | none
  deriving DecidableEq, Repr

@[legal_model] def proofStanding : LegalModel (ProofKind → FactStatus) :=
  ⟨{ source := art62p1
     supporting :=
       [⟨art62p2, .relatedProvision, "被拒绝时承兑人或者付款人应当出具拒绝证明或者退票理由书。"⟩,
        ⟨art63p1, .relatedProvision, "不能取得拒绝证明的，可以依法取得其他有关证明。"⟩,
        ⟨art64p1, .relatedProvision, "破产司法文书具有拒绝证明的效力。"⟩,
        ⟨art64p2, .relatedProvision, "责令终止业务活动的处罚决定具有拒绝证明的效力。"⟩]
     methods := [.literal, .systematic]
     conclusion := "拒绝证明、退票理由书、第63条的其他有关证明以及第64条的司法文书或处罚决定，都可以作为本条要求出示的证明。"
     scopeNote := "只核验证明种类是否足够；证明真假、是否按期取得另查。"
     externalFacts := ["持票人实际出示的是哪一类证明。"] },
   fun k =>
     match k with
     | .none => .negated
     | _ => .established⟩

theorem proof_standing_iff (k : ProofKind) :
    proofStanding.expected k = .established ↔ k ≠ .none := by
  cases k <;> decide

theorem court_bankruptcy_document_has_refusal_proof_effect :
    proofStanding.expected .bankruptcyDocument = proofStanding.expected .refusalCertificate := rfl

theorem administrative_termination_decision_has_refusal_proof_effect :
    proofStanding.expected .terminationDecision = proofStanding.expected .refusalCertificate := rfl

theorem other_legal_proof_is_accepted :
    proofStanding.expected .otherLegalProof = .established := rfl

@[legal_model] def priorRecourseAfterProof : LegalModel (ProofKind → FactStatus) :=
  ⟨{ source := art65p1
     methods := [.literal]
     conclusion := "持票人不能出示拒绝证明、退票理由书或者未按期提供其他合法证明的，丧失对前手的追索权。"
     scopeNote := "只核验对前手的追索权是否因欠缺证明而丧失，不涉及第61条的追索入口。"
     externalFacts := ["持票人能否出示法定证明，是否按期提供其他合法证明。"] },
   fun k =>
     match k with
     | .none => .negated
     | _ => .established⟩

theorem missing_proof_loses_prior_recourse :
    priorRecourseAfterProof.expected .none = .negated := rfl

@[legal_model] def acceptorPayerLiabilityAfterProof : LegalModel (ProofKind → FactStatus) :=
  ⟨{ source := art65p1
     methods := [.literal]
     conclusion := "持票人丧失对前手追索权的，承兑人或者付款人仍应当对持票人承担责任。"
     scopeNote := "只核验承兑人或付款人的责任不因证明缺失而免除，不核定责任范围。"
     externalFacts := ["持票人是否因欠缺证明丧失对前手的追索权。"] },
   fun _ => .established⟩

theorem missing_proof_keeps_acceptor_and_payer_liable :
    acceptorPayerLiabilityAfterProof.expected .none = .established := rfl

theorem proof_loss_never_releases_acceptor_or_payer (k : ProofKind) :
    acceptorPayerLiabilityAfterProof.expected k = .established := by
  cases k <;> rfl

/-! ## 第66、67条：三日通知、逾期后果与书面通知内容 -/

@[legal_source] def art66p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 66, "1"⟩
  quotation := "持票人应当自收到被拒绝承兑或者被拒绝付款的有关证明之日起三日内，将被拒绝事由书面通知其前手；其前手应当自收到通知之日起三日内书面通知其再前手。持票人也可以同时向各汇票债务人发出书面通知。"

@[legal_source] def art66p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 66, "2"⟩
  quotation := "未按照前款规定期限通知的，持票人仍可以行使追索权。因延期通知给其前手或者出票人造成损失的，由没有按照规定期限通知的汇票当事人，承担对该损失的赔偿责任，但是所赔偿的金额以汇票金额为限。"

@[legal_source] def art66p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 66, "3"⟩
  quotation := "在规定期限内将通知按照法定地址或者约定的地址邮寄的，视为已经发出通知。"

@[legal_source] def art67p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 67, "1"⟩
  quotation := "依照前条第一款所作的书面通知，应当记明汇票的主要记载事项，并说明该汇票已被退票。"

@[legal_model] def noticeWindow : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art66p1
     methods := [.literal]
     conclusion := "持票人应当在收到拒绝证明之日起三日内书面通知前手；前手应当在收到通知之日起三日内通知其再前手。"
     scopeNote := "只核验三日期限的算术比较；哪一天算收到、哪一天算发出另查。"
     externalFacts := ["收到有关证明或者收到前手通知的日期，以及发出通知的日期。"] },
   fun receivedOn sentOn =>
     if sentOn ≤ receivedOn + 3 then .established else .negated⟩

theorem notice_within_three_days_iff (receivedOn sentOn : Nat) :
    noticeWindow.expected receivedOn sentOn = .established ↔ sentOn ≤ receivedOn + 3 := by
  by_cases h : sentOn ≤ receivedOn + 3
  · simp [noticeWindow, h]
  · simp [noticeWindow, h]

theorem day_three_is_timely (r : Nat) :
    noticeWindow.expected r (r + 3) = .established := by
  simp [noticeWindow]

theorem day_four_is_late (r : Nat) :
    noticeWindow.expected r (r + 4) = .negated := by
  have h : ¬ (r + 4 ≤ r + 3) := by omega
  simp [noticeWindow, h]

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive NoticeTiming where
  | timely
  | late
  | pending
  deriving DecidableEq, Repr

@[legal_model] def recourseAfterNotice : LegalModel (NoticeTiming → FactStatus) :=
  ⟨{ source := art66p2
     methods := [.literal]
     conclusion := "未按照第66条第1款期限通知的，持票人仍可以行使追索权；是否按期只影响因延期通知造成损失的赔偿。"
     scopeNote := "只核验逾期通知是否消灭追索权，不判断赔偿数额。"
     externalFacts := ["通知是否在法定期限内发出。"] },
   fun _ => .established⟩

theorem late_notice_does_not_bar_recourse :
    recourseAfterNotice.expected .late = .established := rfl

theorem notice_timing_never_bars_recourse (t : NoticeTiming) :
    recourseAfterNotice.expected t = .established := by
  cases t <;> rfl

@[legal_model] def delayDamages : LegalModel (Nat → Nat → Nat) :=
  ⟨{ source := art66p2
     methods := [.literal]
     conclusion := "因延期通知造成损失的，由没有按期通知的当事人赔偿，但赔偿金额以汇票金额为限。"
     scopeNote := "只核验赔偿上限，不判断损失是否存在、因果关系和举证。"
     externalFacts := ["因延期通知给前手或者出票人造成的损失数额、汇票金额。"] },
   fun loss face => Nat.min loss face⟩

theorem damages_never_exceed_bill_amount (loss face : Nat) :
    delayDamages.expected loss face ≤ face := by
  unfold delayDamages
  exact Nat.min_le_right loss face

theorem damages_equal_bill_amount_when_loss_is_larger (loss face : Nat) (h : face ≤ loss) :
    delayDamages.expected loss face = face := by
  unfold delayDamages
  exact Nat.min_eq_right h

theorem damages_equal_loss_when_within_face (loss face : Nat) (h : loss ≤ face) :
    delayDamages.expected loss face = loss := by
  unfold delayDamages
  exact Nat.min_eq_left h

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive Mailing where
  | inTimeAtProperAddress
  | late
  | wrongAddress
  | notMailed
  deriving DecidableEq, Repr

@[legal_model] def deemedNotice : LegalModel (Mailing → FactStatus) :=
  ⟨{ source := art66p3
     methods := [.literal]
     conclusion := "在规定期限内将通知按照法定地址或者约定的地址邮寄的，视为已经发出通知。"
     scopeNote := "只核验本款拟制是否成立；其他邮寄情形是否实际到达另查，不因不符合本款而当然视为未发出。"
     externalFacts := ["是否在期限内邮寄、邮寄地址是否为法定地址或者约定地址。"] },
   fun m =>
     match m with
     | .inTimeAtProperAddress => .established
     | _ => .undetermined⟩

theorem mailed_in_time_to_proper_address_is_deemed_notice :
    deemedNotice.expected .inTimeAtProperAddress = .established := rfl

theorem only_timely_proper_mailing_is_deemed_notice (m : Mailing) :
    deemedNotice.expected m = .established ↔ m = .inTimeAtProperAddress := by
  cases m <;> decide

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive NoticeContent where
  | complete
  | missingMainItems
  | missingDishonor
  | missingBoth
  deriving DecidableEq, Repr

@[legal_model] def noticeContentRule : LegalModel (NoticeContent → FactStatus) :=
  ⟨{ source := art67p1
     methods := [.literal]
     conclusion := "依照第66条第1款发出的书面通知，应当记明汇票的主要记载事项，并说明该汇票已被退票。"
     scopeNote := "只核验两项记载是否齐备，不规定记载的格式。"
     externalFacts := ["书面通知是否记明汇票的主要记载事项、是否说明已被退票。"] },
   fun c =>
     match c with
     | .complete => .established
     | _ => .negated⟩

theorem notice_content_complete_iff (c : NoticeContent) :
    noticeContentRule.expected c = .established ↔ c = .complete := by
  cases c <;> decide

/-! ## 第68、69条：连带责任、任意追索与身份限制 -/

@[legal_source] def art68p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 68, "1"⟩
  quotation := "汇票的出票人、背书人、承兑人和保证人对持票人承担连带责任。"

@[legal_source] def art68p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 68, "2"⟩
  quotation := "持票人可以不按照汇票债务人的先后顺序，对其中任何一人、数人或者全体行使追索权。"

@[legal_source] def art68p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 68, "3"⟩
  quotation := "持票人对汇票债务人中的一人或者数人已经进行追索的，对其他汇票债务人仍可以行使追索权。被追索人清偿债务后，与持票人享有同一权利。"

@[legal_source] def art69p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 69, "1"⟩
  quotation := "持票人为出票人的，对其前手无追索权。持票人为背书人的，对其后手无追索权。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive BillParty where
  | drawer
  | endorser
  | acceptor
  | guarantor
  deriving DecidableEq, Repr

@[legal_model] def jointLiability : LegalModel (BillParty → FactStatus) :=
  ⟨{ source := art68p1
     methods := [.literal]
     conclusion := "汇票的出票人、背书人、承兑人和保证人对持票人承担连带责任。"
     scopeNote := "只核验四类主体都在连带责任之列，不判断某一主体是否实际在票上签章。"
     externalFacts := ["被主张负责的主体属于出票人、背书人、承兑人还是保证人。"] },
   fun _ => .established⟩

theorem all_four_party_classes_are_jointly_liable (p : BillParty) :
    jointLiability.expected p = .established := by
  cases p <;> rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive PursuitScope where
  | one
  | several
  | all
  | none
  deriving DecidableEq, Repr

@[legal_model] def pursuitScope : LegalModel (PursuitScope → Bool → FactStatus) :=
  ⟨{ source := art68p2
     methods := [.literal]
     conclusion := "持票人可以不按照汇票债务人的先后顺序，对其中任何一人、数人或者全体行使追索权。"
     scopeNote := "只核验追索对象可以任选一人、数人或者全体，不评价对每一对象的具体主张是否成立。"
     externalFacts := ["持票人选择追索的汇票债务人范围，以及选择是否按先后顺序。"] },
   fun scope _byOrder =>
     match scope with
     | .none => .negated
     | _ => .established⟩

theorem any_nonempty_scope_may_be_pursued (s : PursuitScope) (order : Bool) :
    pursuitScope.expected s order = .established ↔ s ≠ .none := by
  cases s <;> cases order <;> decide

theorem pursuit_order_does_not_change_permission (s : PursuitScope) :
    pursuitScope.expected s true = pursuitScope.expected s false := rfl

@[legal_model] def continuingRecourse : LegalModel (Bool → FactStatus) :=
  ⟨{ source := art68p3
     methods := [.literal]
     conclusion := "持票人对汇票债务人中的一人或者数人已经进行追索的，对其他汇票债务人仍可以行使追索权。"
     scopeNote := "只核验对部分债务人的追索不消灭对其余债务人的追索权。"
     externalFacts := ["持票人是否已对一人或者数人进行过追索。"] },
   fun _ => .established⟩

theorem partial_pursuit_does_not_exhaust_recourse :
    continuingRecourse.expected true = .established := rfl

theorem partial_pursuit_leaves_other_debtors_open (b : Bool) :
    continuingRecourse.expected b = .established := by
  cases b <;> rfl

@[legal_model] def subrogatedRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art68p3
     methods := [.literal]
     conclusion := "被追索人清偿债务后，与持票人享有同一权利。"
     scopeNote := "只核验清偿后取得与持票人同一的权利；清偿是否合法、权利范围另查。"
     externalFacts := ["被追索人是否已经清偿债务。"] },
   fun cleared =>
     match cleared with
     | .established => .established
     | _ => .undetermined⟩

theorem recourse_debtor_who_pays_enjoys_holders_rights :
    subrogatedRight.expected .established = .established := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive HolderRole where
  | ordinary
  | drawer
  | endorser
  deriving DecidableEq, Repr

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive RecourseTarget where
  | prior
  | subsequent
  deriving DecidableEq, Repr

@[legal_model] def roleBar : LegalModel (HolderRole → RecourseTarget → FactStatus) :=
  ⟨{ source := art69p1
     methods := [.literal]
     conclusion := "持票人为出票人的，对其前手无追索权；持票人为背书人的，对其后手无追索权。"
     scopeNote := "只核验第69条排除的两类追索对象，不判断其他追索是否成立。"
     externalFacts := ["持票人在汇票上的身份，以及被追索对象位于其前手还是后手。"] },
   fun role target =>
     match role, target with
     | .drawer, .prior => .established
     | .endorser, .subsequent => .established
     | _, _ => .negated⟩

theorem only_drawer_prior_and_endorser_subsequent_are_barred
    (r : HolderRole) (t : RecourseTarget) :
    roleBar.expected r t = .established ↔
      (r = .drawer ∧ t = .prior) ∨ (r = .endorser ∧ t = .subsequent) := by
  cases r <;> cases t <;> decide

/-! ## 第70、71、72条：追索金额、再追索金额与责任解除 -/

@[legal_source] def art70p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 70, "1"⟩
  quotation := "持票人行使追索权，可以请求被追索人支付下列金额和费用：（一）被拒绝付款的汇票金额；（二）汇票金额自到期日或者提示付款日起至清偿日止，按照中国人民银行规定的利率计算的利息；（三）取得有关拒绝证明和发出通知书的费用。"

@[legal_source] def art71p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 71, "1"⟩
  quotation := "被追索人依照前条规定清偿后，可以向其他汇票债务人行使再追索权，请求其他汇票债务人支付下列金额和费用：（一）已经清偿的全部金额；（二）前项金额自清偿日起至再追索清偿日止，按照中国人民银行规定的利率计算的利息；（三）发出通知书的费用。"

@[legal_source] def art72p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 72, "1"⟩
  quotation := "被追索人依照前二条规定清偿债务后，其责任解除。"

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive ClaimHead where
  | principal
  | interest
  | proofObtainingCost
  | noticeCost
  deriving DecidableEq, Repr

@[legal_model] def recourseHeads : LegalModel (ClaimHead → FactStatus) :=
  ⟨{ source := art70p1
     methods := [.literal]
     conclusion := "持票人行使追索权，可以请求被追索人支付被拒绝付款的汇票金额、汇票金额的利息，以及取得拒绝证明和发出通知的费用。"
     scopeNote := "只核验第70条列举的请求项目，不计算利息金额。"
     externalFacts := ["持票人请求支付的金额和费用属于哪一项。"] },
   fun _ => .established⟩

theorem recourse_claim_heads_are_all_available (h : ClaimHead) :
    recourseHeads.expected h = .established := by
  cases h <;> rfl

@[legal_model] def rerecourseHeads : LegalModel (ClaimHead → FactStatus) :=
  ⟨{ source := art71p1
     supporting := [⟨art70p1, .relatedProvision, "前条可以请求取得拒绝证明的费用；再追索条只列发出通知书的费用。"⟩]
     methods := [.literal, .systematic]
     conclusion := "再追索可以请求已经清偿的全部金额、该金额的利息以及发出通知书的费用；本条没有列取得拒绝证明的费用。"
     scopeNote := "只核验第71条列举的请求项目，不判断实际发生的费用能否在别的依据下请求。"
     externalFacts := ["再追索请求支付的金额和费用属于哪一项。"] },
   fun h =>
     match h with
     | .proofObtainingCost => .negated
     | _ => .established⟩

theorem proof_obtaining_cost_drops_out_of_rerecourse :
    rerecourseHeads.expected .proofObtainingCost = .negated := rfl

theorem rerecourse_claim_heads_iff (h : ClaimHead) :
    rerecourseHeads.expected h = .established ↔ h ≠ .proofObtainingCost := by
  cases h <;> decide

@[legal_model] def recourseTotal : LegalModel (Nat → Nat → Nat → Nat) :=
  ⟨{ source := art70p1
     methods := [.literal]
     conclusion := "第70条的请求金额是汇票金额、利息与取得拒绝证明和发出通知的费用之和。"
     scopeNote := "只给出相加结构，不核定各分项数额。"
     externalFacts := ["被拒绝付款的汇票金额、利息数额、取得拒绝证明和发出通知的费用数额。"] },
   fun bill interest cost => bill + interest + cost⟩

@[legal_model] def rerecourseTotal : LegalModel (Nat → Nat → Nat → Nat) :=
  ⟨{ source := art71p1
     methods := [.literal]
     conclusion := "第71条以已经清偿的全部金额为基数，加上该金额的利息和发出通知的费用。"
     scopeNote := "只给出相加结构，不核定各分项数额。"
     externalFacts := ["已经清偿的全部金额、利息数额、发出通知的费用数额。"] },
   fun paid interest noticeCost => paid + interest + noticeCost⟩

theorem rerecourse_starts_from_the_whole_paid_amount
    (bill interest cost interest2 notice : Nat) :
    rerecourseTotal.expected (recourseTotal.expected bill interest cost) interest2 notice =
      bill + interest + cost + interest2 + notice := rfl

@[legal_auxiliary "本专题的枚举取值，只用于区分核验情形，不自动认定法律含义"]
inductive Satisfaction where
  | paidUnder70or71
  | unpaid
  | partPaid
  deriving DecidableEq, Repr

@[legal_model] def dischargeAfterPayment : LegalModel (Satisfaction → FactStatus) :=
  ⟨{ source := art72p1
     methods := [.literal]
     conclusion := "被追索人依照第70、71条规定清偿债务后，其责任解除。"
     scopeNote := "只核验依照前两条清偿后的责任解除；部分清偿或者清偿是否符合前两条另查。"
     externalFacts := ["被追索人是否已依照第70、71条清偿债务。"] },
   fun s =>
     match s with
     | .paidUnder70or71 => .established
     | _ => .undetermined⟩

theorem full_clearing_under_70_or_71_discharges_debtor :
    dischargeAfterPayment.expected .paidUnder70or71 = .established := rfl

example :
    maturityRecourse.expected .refusedPayment = .established ∧
    priorRecourseAfterProof.expected .none = .negated ∧
    noticeWindow.expected 10 13 = .established ∧
    delayDamages.expected 500000 300000 = 300000 ∧
    roleBar.expected .drawer .prior = .established ∧
    rerecourseHeads.expected .proofObtainingCost = .negated := by
  decide

end CnLaw.Semantics.NegotiableInstruments.Recourse