----------------------------- MODULE PuzzleFiles -----------------------------
CONSTANT Fixed
VARIABLES phase, reads, accepted, intent, obsoleteApplied
vars == <<phase, reads, accepted, intent, obsoleteApplied>>
Tokens == {1, 2}

Init == /\ phase = "idle" /\ reads = {} /\ accepted = 0
        /\ intent = 0 /\ obsoleteApplied = FALSE

Read(t) ==
    /\ phase # "library" /\ t \notin reads
    /\ phase' = "reading" /\ reads' = reads \cup {t}
    /\ accepted' = t /\ intent' = t /\ obsoleteApplied' = FALSE

OpenLibrary ==
    /\ phase # "library" /\ phase' = "library" /\ intent' = 0
    /\ accepted' = IF Fixed THEN 0 ELSE accepted
    /\ UNCHANGED <<reads, obsoleteApplied>>

Finish(t, ok) ==
    /\ t \in reads /\ reads' = reads \ {t}
    /\ obsoleteApplied' = (accepted = t /\ intent # t)
    /\ IF accepted = t THEN
          /\ phase' = IF ok THEN "idle" ELSE IF phase = "library" THEN phase ELSE "error"
          /\ accepted' = 0 /\ intent' = 0
       ELSE UNCHANGED <<phase, accepted, intent>>

\* Closing the library can leave an old file read in progress.
Dismiss ==
    /\ phase \in {"library","error"} /\ phase' = "idle"
    /\ UNCHANGED <<reads, accepted, intent, obsoleteApplied>>

\* Opening another workspace unmounts the toolbar.
Replace == /\ phase' = "idle" /\ accepted' = 0 /\ intent' = 0
           /\ UNCHANGED <<reads, obsoleteApplied>>

Next == \/ \E t \in Tokens : Read(t)
        \/ \E t \in Tokens, ok \in BOOLEAN : Finish(t,ok)
        \/ OpenLibrary \/ Dismiss \/ Replace

TypeOK == /\ phase \in {"idle","reading","library","error"} /\ reads \subseteq Tokens
          /\ {intent, accepted} \subseteq (Tokens \cup {0}) /\ obsoleteApplied \in BOOLEAN
OnlyCurrentReadApplies == ~obsoleteApplied
ReadingHasOwner == phase = "reading" => (accepted = intent /\ intent \in reads)
=============================================================================
