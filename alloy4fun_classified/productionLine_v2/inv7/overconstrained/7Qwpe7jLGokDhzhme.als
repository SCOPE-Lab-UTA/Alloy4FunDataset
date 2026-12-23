// Submission 7Qwpe7jLGokDhzhme; model productionLine_v2; target inv7
// Original bounds: for 3.
// The exact original comparison context, including feedback instrumentation, is preserved.
sig Workstation {
	workers : set Worker,
	succ : set Workstation
}
one sig begin, end in Workstation {}

sig Worker {}
sig Human, Robot extends Worker {}

abstract sig Product {
	parts : set Product	
}

sig Material extends Product {}

sig Component extends Product {
	workstation : set Workstation
}

sig Dangerous in Product {}

// Specify the following properties
// You can check their correctness with the different commands and
// when specifying each property you can assume all the previous ones to be true

pred inv1 {
	// Workers are either human or robots
  	all w : Worker | w in Human or w in Robot
	all w : Worker | w in Human implies w not in Robot
  	all w : Worker | w in Robot implies w not in Human
}


pred inv2 {
	// Every workstation has workers and every worker works in one workstation
	all w : Workstation | some w.workers
  	Workstation.workers = Worker
  	all w : Worker | all disj w1,w2 : Workstation | w in w1.workers and w in w2.workers implies w1=w2
}


pred inv3 {
	// Every component is assembled in one workstation
	all c : Component | one c.workstation
}


pred inv4 {
	// Components must have parts and materials have no parts
	all c : Component | some c.parts
  	all c : Material | no c.parts 
}


pred inv5 {
	// Humans and robots cannot work together
	all w : Workstation | no w.workers-Human or no w.workers-Robot
}


pred inv6 {
	// Components cannot be their own parts
	all c : Component | c not in c.^parts
}


pred inv7 {
	// Components built of dangerous parts are also dangerous
  	all c : Product | c.^parts not in Dangerous implies c not in Dangerous
	all c : Product | c.^parts in Dangerous implies c in Dangerous
}


pred inv8 {
	// Dangerous components cannot be assembled by humans
	all c : Component | c in Dangerous implies c.workstation.workers not in Human
}


pred inv9 {
	// The workstations form a single line between begin and end
  	begin not in begin.^succ 
  	begin.^succ = Workstation-begin
  	one begin.succ implies end in begin.^succ and end != begin
  	no end.succ
  	all w : Workstation - end | one w.succ and w not in w.^succ and end in w.^succ
  	all w : Workstation - begin | begin not in w.^succ
}


pred inv10 {
	// The parts of a component must be assembled before it in the production line
	all c : Component | c in Component.parts implies no c.workstation
}

// Original hidden exercise declarations:
//SECRET
pred inv1o {
	Worker = Human + Robot	
}

//SECRET
check inv1 {
	inv1 iff inv1o
} for 2

//SECRET
pred inv2o {
	workers in Workstation one -> some Worker
}

//SECRET
check inv2 {
	inv1o implies
	(inv2 iff inv2o)
} for 2

//SECRET
pred inv3o {
	all c : Component | one c.workstation
}

//SECRET
check inv3 {
	inv1o and inv2o implies
	(inv3 iff inv3o)
} for 2

//SECRET
pred inv4o {
	all c : Component | some c.parts
	all m : Material | no m.parts	

}

//SECRET
check inv4 {
	inv1o and inv2o and inv3o implies
	(inv4 iff inv4o)
} for 2

//SECRET
pred inv5o {
	all c : Workstation | no (c.workers & Human) or no (c.workers & Robot)
}

//SECRET
check inv5 {
	inv1o and inv2o and inv3o and inv4o implies
	(inv5 iff inv5o)
} for 2

//SECRET
pred inv6o {
	no c : Component | c in c.^parts
}

//SECRET
check inv6 {
	inv1o and inv2o and inv3o and inv4o and inv5o implies
	(inv6 iff inv6o)
} for 3

//SECRET
pred inv7o {
	all c : Component | some c.parts & Dangerous implies c in Dangerous
}

//SECRET
check inv7 {
	inv1o and inv2o and inv3o and inv4o and inv5o and inv6o implies
	(inv7 iff inv7o)
} for 3

//SECRET
pred inv8o {
	all c : Component & Dangerous | no c.workstation.workers & Human
}

//SECRET
check inv8 {
	inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o implies
	(inv8 iff inv8o)
} for 3

//SECRET
pred inv9o {
	all w : Workstation - end | one w.succ
	no end.succ
	Workstation in begin.*succ
}

//SECRET
check inv9 {
	inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o implies
	(inv9 iff inv9o)
} for 4

//SECRET
pred inv10o {
	all c : Component, p : c.parts | p.workstation in ^succ.(c.workstation)
}

//SECRET
check inv10 {
	inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o implies
	(inv10 iff inv10o)
} for 4

// Only this invariant is classified by the following commands:
pred ODD_student { inv7 }
pred ODD_oracle { inv7o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o }
run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
