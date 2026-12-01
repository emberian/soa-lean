# lane J (Bostrom) notes

Status: DONE. `SOA/Bostrom.lean` (imports `SOA.Multiverse`), `lake env lean` clean,
`lake build SOA.Bostrom` green. No sorry/admit/axiom/native_decide. Axioms:
`lanes/bostrom-axioms.lean` -> `lanes/bostrom-axioms.log`, all [propext, Classical.choice, Quot.sound].

Sources read (fetched to `source/bostrom/`, text in `chapter-N.txt`): Anthropic Bias ch. 6
(Leslie's DA, eq. (#) with 5%/95%, 200 bn / 200 tn, rank 60 bn -> .98), ch. 7 (SIA cancels DA,
Kopf et al. 1994 as cited there; Presumptuous Philosopher), ch. 9 (Adam & Eve, Lazy Adam,
Eve's card trick, UN++ with 90% bursts and factor m). Armstrong post §2.1, §2.5, §2.6, §3.2, §4 table.

## Design
Everything as odds between two worlds (priorOdds / labelOdds / postOdds), so the normaliser
cancels (`labelOdds_eq`, `postOdds_eq`). Doomsday observers are birth ranks, `O = ℕ`,
`humans N w = range (N w)`; labelPost needs no Fintype. History-level statements use a general
finite `O` and reference class `R`.

## Findings (what is true)
- Census over all humans: odds x N₂/N₁ (Bostrom's numbers: 1:19 -> 1000:19 exactly).
- Address: prior odds (and prior on events when rank r exists in every world).
- Armstrong's "history pins identity => no DA" is false for the all-humans census
  (`postOdds_censusBridge`: shift survives any Exclusive history). It is true for the census over
  the history's own reference class `historyClass R K h` (= address bridge at o). Mixture:
  factor (a/|R1| + c)/(a/|R2| + c). So SOA's "no Doomsday" needs: all-humans census bridges have
  negligible P_L weight. Not derived.
- PP: SIA's N₂/N₁ factor requires a history shared equally by all observers; census indifferent;
  mixture (a + c|R1|)/(a + c|R2|): SOA-as-mixture is presumptuous unless c << a/|R2|.
  Address on n copies = freeCopiedBridge (factor n, Multiverse.joint_freeCopiedBridge);
  census over copies = Multiverse.copiedCensus (no factor).
- Lazy Adam: census odds x (2+M)/2, plan-dependent, P(deer) -> 1; address = prior for every plan.
- UN++: census odds of k bursts / m^k for any prior; with iid 90% bursts (Measure.pi)
  P(no bursts) = (1 + 9/m)^{-n} -> 1 as m -> ∞; address = (1/10)^n.

## Not done
- Eve's card trick (same structure as Lazy Adam; not separately stated).
- No connection to the universal machine: bridge weights a, c are free parameters.
- Gott's delta-t version not formalised (Bostrom calls it incorrect).

# Quest 2: Elga 2000 / Lewis 2001 (SOA/SleepingBeautyCanon.lean)

Status: DONE, green, `lake build SOA.SleepingBeautyCanon` ok, axioms in lanes/sbcanon-axioms.log
(all [propext, Classical.choice, Quot.sound]). Both papers read in full:
source/canon/elga2000.{pdf,txt} (princeton.edu/~adame), source/canon/lewis2001.{pdf,txt}
(fitelson.org copy of Analysis 61.3 pp. 171-176).

Model: Forgetful.Awakening weights w (ℚ); streams [wake, monday] for H1,T1 and [wake, tuesday]
for T2; P = credAfter w [wake], P+ = credAfter w [wake, monday] (real SOA posterior, Lewis (2)-(4)
are theorems). Premises: Indifference (w T1 = w T2), ElgaPremise (E1, w H1 = w T1),
LewisPremise (L2, w H1 = w T1 + w T2). Results: elga_argument (E4-E6), lewis_argument (L3-L7),
antinomy, jump_eq_sixth_iff (jump = 1/6 iff E1 or L2), slot = Elga, census = Lewis,
elga_lewis_disagreement, mix_premises (P_L mixtures violate both), lewisPlus_eq_wednesday_death,
elga_is_slot / lewis_is_census (General, via Duplication with A = Monday).
Not formalised: the arguments for choosing a premise (Elga's toss-after-Monday + chance-credence;
Lewis's proviso). Bridge weights free.

# Quest 3: Dutch books (SOA/DutchBooks.lean)

Status: DONE, green, axioms lanes/dutch-axioms.log (all standard). Sources: Hitchcock 2004
(joelvelasco.net copy, text layer), Briggs 2010 (joelvelasco.net scan; OCR by tesseract into
source/canon/briggs2010.txt; read parts 1-3, skimmed 4). Protocol = Hitchcock §6 (Sunday bet once,
same awakening bet each awakening). Results: thirder odds immune; accepted bet with negative total
completes to a book; linear rule bookable iff d_T ≠ 2 d_H; CDT iff p ≠ 1/3, EDT iff p ≠ 1/2;
Hitchcock's and Briggs's books (ε = 1, loss 2); correspondence: slot egoist = CDT thirder = total,
census egoist = CDT halfer = average, EDT halfer = total; SOA mixture a·slot + c·census: egoist
bookable iff c ≠ 0, EDT-with-mixture-credence iff a ≠ 0.
Not done: Briggs's general Teller-based immunity (only this protocol), Halpern, Draper-Pust,
scoring rules (Briggs part 4), stability argument (part 5).

# Quest 4: general immunity (SOA/DutchBooksGeneral.lean)
Green; axioms lanes/dutchgen-axioms.log. Finite worlds, information states S with counts n w s,
books with finitely many Sunday and state-tagged awakening bets. exists_dutchBook_iff: book iff
some accepted bet has negative thirder value. CDT+Thirder Rule and EDT+Halfer Rule immune. Lewis
P+ = 2/3 bookable (Draper-Pust per Briggs). Stopped: Farkas converse (credence must be the rule's)
only in the 2-world case (DutchBooks.exists_dutchBook_linear_iff).
