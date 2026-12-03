----------------------------- MODULE LiveSolver -----------------------------
EXTENDS Integers
CONSTANT Fixed, MaxRevision
VARIABLES revision, eligible, phase, requests, resultRevision, expanded
vars == <<revision, eligible, phase, requests, resultRevision, expanded>>

Init == /\ revision = 0 /\ eligible = FALSE /\ phase = "idle" /\ requests = {}
        /\ resultRevision = -1 /\ expanded = FALSE

Edit(ok) ==
    /\ revision < MaxRevision
    /\ revision' = revision + 1 /\ eligible' = ok
    /\ phase' = IF ok THEN "waiting" ELSE "idle"
    /\ resultRevision' = -1 /\ UNCHANGED <<requests, expanded>>

Start == /\ phase = "waiting" /\ phase' = "running"
         /\ requests' = requests \cup {revision}
         /\ UNCHANGED <<revision, eligible, resultRevision, expanded>>

\* A synchronous Worker constructor exception used to escape the promise handler.
StartFailure == /\ phase = "waiting"
                /\ phase' = IF Fixed THEN "failed" ELSE "stranded"
                /\ resultRevision' = IF Fixed THEN revision ELSE -1
                /\ UNCHANGED <<revision, eligible, requests, expanded>>

Reply(r, outcome) ==
    /\ r \in requests /\ requests' = requests \ {r}
    /\ LET accepted == r = revision /\ phase = "running"
       IN /\ phase' = IF accepted THEN outcome ELSE phase
          /\ resultRevision' = IF accepted THEN r ELSE resultRevision
    /\ UNCHANGED <<revision, eligible, expanded>>

Toggle == /\ (eligible \/ expanded) /\ expanded' = ~expanded
          /\ UNCHANGED <<revision, eligible, phase, requests, resultRevision>>

Next == \/ \E ok \in BOOLEAN : Edit(ok)
        \/ Start \/ StartFailure
        \/ \E r \in requests, outcome \in {"done", "failed"} : Reply(r, outcome)
        \/ Toggle
        \/ UNCHANGED vars

TypeOK == /\ revision \in 0..MaxRevision /\ eligible \in BOOLEAN /\ expanded \in BOOLEAN
          /\ requests \subseteq 0..revision /\ resultRevision \in ({-1} \cup 0..revision)
          /\ phase \in {"idle","waiting","running","done","failed","stranded"}
CurrentResult == /\ (phase = "idle") = ~eligible
                 /\ IF phase \in {"done","failed"} THEN resultRevision = revision
                    ELSE resultRevision = -1
NoStrandedSearch == phase # "stranded"
HeadingSearching == phase \in {"waiting", "running", "stranded"}
DetailSearching == phase = "running" \/ (Fixed /\ phase = "waiting")
ConsistentFeedback == expanded => (HeadingSearching = DetailSearching)
=============================================================================
