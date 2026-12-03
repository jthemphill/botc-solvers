-------------------------- MODULE ReportNavigation --------------------------
CONSTANT Fixed
VARIABLES section, origin, player, openedFrom, lastClose, hasPlayers
vars == <<section, origin, player, openedFrom, lastClose, hasPlayers>>
Sections == {"sheet", "players", "other"}
Players == {"A", "B"}

Init == /\ section = "sheet" /\ origin = "none" /\ player = "A"
        /\ openedFrom = "none" /\ lastClose = "none" /\ hasPlayers = TRUE

Navigate(s) ==
    /\ section' = s /\ lastClose' = "none"
    /\ origin' = IF Fixed THEN "none" ELSE origin
    /\ openedFrom' = IF Fixed THEN "none" ELSE openedFrom
    /\ UNCHANGED <<player, hasPlayers>>

Open(p) ==
    /\ hasPlayers /\ ~(section = "players" /\ origin # "none" /\ player = p)
    /\ player' = p /\ section' = "players"
    /\ origin' = IF section = "sheet" THEN "sheet" ELSE "players"
    /\ openedFrom' = origin' /\ lastClose' = "none" /\ UNCHANGED hasPlayers

PageTo(p) ==
    /\ hasPlayers /\ section = "players" /\ origin # "none" /\ p # player
    /\ player' = p /\ origin' = IF Fixed THEN origin ELSE "players"
    /\ UNCHANGED <<section, openedFrom, lastClose, hasPlayers>>

Close ==
    /\ hasPlayers /\ section = "players" /\ origin # "none"
    /\ section' = origin /\ lastClose' = openedFrom
    /\ origin' = "none" /\ openedFrom' = "none" /\ UNCHANGED <<player, hasPlayers>>

ChangeRoster ==
    /\ hasPlayers' = ~hasPlayers
    /\ origin' = IF Fixed /\ hasPlayers THEN "none" ELSE origin
    /\ openedFrom' = IF Fixed /\ hasPlayers THEN "none" ELSE openedFrom
    /\ lastClose' = "none" /\ UNCHANGED <<player, section>>

Next == \/ \E s \in Sections : Navigate(s)
        \/ \E p \in Players : Open(p) \/ PageTo(p)
        \/ Close \/ ChangeRoster

TypeOK == /\ section \in Sections /\ player \in Players
          /\ hasPlayers \in BOOLEAN
          /\ {origin, openedFrom, lastClose} \subseteq {"none", "sheet", "players"}
ReportHasPlayer == origin # "none" => hasPlayers
ReportOnlyInPlayers == origin # "none" => section = "players"
CloseReturnsToOrigin == lastClose # "none" => section = lastClose
=============================================================================
