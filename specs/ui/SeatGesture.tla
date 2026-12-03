----------------------------- MODULE SeatGesture -----------------------------
EXTENDS Sequences
CONSTANT Fixed
VARIABLES phase, owner, order, source, target, captured, foreignChange
vars == <<phase, owner, order, source, target, captured, foreignChange>>
Pointers == {1, 2}
Seats == {"A", "B"}
Orders == {<<"A","B">>, <<"B","A">>, <<"A">>, <<"B">>, <<>>}
Init == /\ phase = "idle" /\ owner = 0 /\ order = <<"A","B">>
        /\ source = "none" /\ target = "none" /\ captured = FALSE /\ foreignChange = "none"
Present(s) == \E i \in DOMAIN order : order[i] = s
Active == phase \in {"pressed","circle","list"}
Owned(p) == ~Fixed \/ p = owner
Clear(next) == /\ phase' = next /\ owner' = 0 /\ source' = "none" /\ target' = "none" /\ captured' = FALSE

Down(p, s, mode) ==
    /\ Present(s) /\ (~Active \/ ~Fixed)
    /\ phase' = mode /\ source' = s /\ target' = s /\ owner' = p
    /\ foreignChange' = IF Active /\ owner # p THEN "gesture" ELSE "none"
    /\ captured' = TRUE /\ UNCHANGED order

Move(p, t) ==
    /\ Active /\ Owned(p)
    /\ (Present(t) \/ (t = "trash" /\ phase # "list"))
    /\ phase' = IF phase = "list" THEN "list" ELSE "circle"
    /\ target' = t /\ foreignChange' = IF p # owner THEN "gesture" ELSE "none"
    /\ UNCHANGED <<owner, source, order, captured>>

\* Release samples the final pointer position for a drag.
Up(p, t) ==
    /\ Active /\ Owned(p)
    /\ (Present(t) \/ (t = "trash" /\ phase # "list"))
    /\ order' = IF phase = "pressed" \/ source = t THEN order
                ELSE IF t = "trash" THEN SelectSeq(order, LAMBDA s : s # source)
                ELSE <<order[2],order[1]>>
    /\ Clear(IF phase = "circle" THEN "released" ELSE "idle")
    /\ foreignChange' = IF p = owner THEN "none" ELSE IF order' # order THEN "seats" ELSE "gesture"

Cancel(p, lost) ==
    /\ Active /\ Owned(p)
    /\ IF lost /\ ~Fixed THEN /\ captured' = FALSE /\ UNCHANGED <<phase, owner, source, target>>
                           ELSE Clear(IF phase = "circle" /\ Fixed THEN "released" ELSE "idle")
    /\ foreignChange' = IF (~lost \/ Fixed) /\ p # owner THEN "gesture" ELSE "none"
    /\ UNCHANGED order

Next == \/ \E p \in Pointers, s \in Seats, m \in {"pressed","list"} : Down(p,s,m)
        \/ \E p \in Pointers, t \in Seats \cup {"trash"} : Move(p,t) \/ Up(p,t)
        \/ \E p \in Pointers, lost \in BOOLEAN : Cancel(p,lost)
        \/ /\ phase = "released" /\ phase' = "idle"
           /\ UNCHANGED <<owner, order, source, target, captured, foreignChange>>
        \/ UNCHANGED vars

TypeOK == /\ phase \in {"idle","released","pressed","circle","list"} /\ owner \in Pointers \cup {0}
          /\ order \in Orders /\ source \in Seats \cup {"none"}
          /\ target \in Seats \cup {"none","trash"} /\ foreignChange \in {"none", "gesture", "seats"} /\ captured \in BOOLEAN
ValidPreview == IF ~Active THEN owner = 0 /\ source = "none" /\ target = "none"
                ELSE owner \in Pointers /\ Present(source) /\ (Present(target) \/ (phase = "circle" /\ target = "trash"))
CaptureMatchesGesture == captured = Active
OnlyOwnerChangesGesture == foreignChange = "none"
OnlyOwnerEditsSeats == foreignChange # "seats"
=============================================================================
