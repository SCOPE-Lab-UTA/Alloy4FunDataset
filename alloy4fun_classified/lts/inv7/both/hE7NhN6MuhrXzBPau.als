/*
A labeled transition system (LTS) is comprised by States, a sub-set
of which are Initial, connected by transitions, here represented by 
Events.
*/
sig State {
        trans : Event -> State
}
sig Init in State {}
sig Event {}

/*
The LTS does not contain deadlocks, ie, each state has at least a 
transition.
*/
pred inv1 {
	all s : State | some s.trans
}

/*
There is a single initial state.
*/
pred inv2 {
	one Init
}

/*
The LTS is deterministic, ie, each state has at most a transition for each event.
*/
pred inv3 {
	all s : State, e : Event | lone e.(s.trans)
}

/*
All states are reachable from an initial state.
*/
fun onlyStates : set State -> State {
  	{ s1,s2: State | some e: Event | s1->e->s2 in trans } 
  
}
pred inv4 {
  		all s: State | s in Init.^onlyStates
}

/*
All the states have the same events available.
*/
fun getEventsOfState[s1: State] : Event {
  	{ e: Event | some s2: State | s1->e->s2 in trans }
}

pred inv5 {
	all s1, s2: State | getEventsOfState[s1] = getEventsOfState[s2]
}

/*
Each event is available in at least a state.
*/
pred inv6 {
	all e: Event | some s: State | e in getEventsOfState[s]
}

/*
The LTS is reversible, ie, from a reacheable state it is always possible 
to return to an initial state.
*/

pred isReachableFromState[s: State, i: State] {
  	s in i.*onlyStates
}

pred inv7 {
	all s : State | some i: Init | s.isReachableFromState[i] implies i.isReachableFromState[s]
}

assert bla {
  	all i: Init | i.isReachableFromState[i]
}

check bla

//SECRET
pred inv1o {
	all s:State | some s.trans
}

//SECRET
pred inv2o {
	one Init
}

//SECRET
pred inv3o {
	all s : State, e : Event | lone e.(s.trans)
}

//SECRET
pred inv4o {
	let ts = {s1,s2:State | some e:Event | s1->e->s2 in trans} |
	all s:State | some i:Init | s in i.^ts
}

//SECRET
pred inv5o {
	all s1,s2:State | s1.trans.State = s2.trans.State
}

//SECRET
pred inv6o {
	State.trans.State = Event
}

//SECRET
pred inv7o {
	let ts = {s1,s2:State | some e:Event | s1->e->s2 in trans} |
	all s:Init.^ts | some i:Init | i in s.^ts
}

// --- Output Directed Debugging (ODD) Comparisons ---
pred ODD_student { inv7 }
pred ODD_oracle { inv7o }
pred ODD_context { }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
