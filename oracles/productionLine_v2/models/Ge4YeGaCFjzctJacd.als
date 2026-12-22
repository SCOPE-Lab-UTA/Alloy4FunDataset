// Submission Ge4YeGaCFjzctJacd; model productionLine_v2; target inv10
// Original bounds: for 4.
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
	all w:Worker | w in Human or w in Robot
}


pred inv2 {
	// Every workstation has workers and every worker works in one workstation

  
all a1,a2:Workstation | (some b:Worker | a1->b in workers and a2->b in workers) implies a1 = a2
all b:Worker | some a:Workstation | a->b in workers
all a:Workstation | some b:Worker | a->b in workers
}


pred inv3 {
	// Every component is assembled in one workstation

  
  all a:Component | some b:Workstation | a->b in workstation
  all a1,a2:Workstation | (some b:Component | b->a1 in workstation and b->a2 in workstation) implies a1 = a2

}


pred inv4 {
	// Components must have parts and materials have no parts
	
  
  	  all a:Component | some b:Product | a->b in parts
  		all a:Product,b:Product | a->b in parts implies a in Component

}


pred inv5 {
	// Humans and robots cannot work together

  

	
	all w:Workstation | w.workers in Human or w.workers in Robot
}


pred inv6 {
	// Components cannot be their own parts
  
  	all p:Product | p->p  not in ^parts

}


pred inv7 {
	// Components built of dangerous parts are also dangerous

  all p:Product | (some d:Dangerous | d in p.^parts) implies p in Dangerous

}


pred inv8 {
	// Dangerous components cannot be assembled by humans
  no Human&(Dangerous.workstation).workers


}


pred inv9 {
	// The workstations form a single line between begin and end






	all w:Workstation | begin->w in *succ
	all w1:Workstation | some w2:Workstation | w1->w2 in succ or w1 in end
	all w1,w2:Workstation | (some w3:Workstation | w3->w1 in succ and w3->w2 in succ) implies w1 = w2
	all w:Workstation | not end->w in succ
}


pred inv10 {
	// The parts of a component must be assembled before it in the production line

 
  all p:Component,w:Workstation | p->w in ^parts.workstation implies p->w in workstation.~^succ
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
pred ODD_student { inv10 }
pred ODD_oracle { inv10o }
pred ODD_context { inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o and inv8o and inv9o }
run ODD_feasible { ODD_context } for 4
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 4
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 4
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 4
