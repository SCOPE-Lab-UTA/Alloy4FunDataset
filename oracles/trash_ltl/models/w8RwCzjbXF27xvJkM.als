// Submission w8RwCzjbXF27xvJkM; model trash_ltl; target prop20
// Original bounds: for 3.
// The exact original comparison context, including feedback instrumentation, is preserved.
var sig File {
	var link : lone File
}
var sig Trash in File {}
var sig Protected in File {}

pred prop1 {
  historically (no Trash and no Protected)
	
}

pred prop2 {
	no File  and after some File
}

pred prop3 {
	always some File
}

pred prop4 {
 	eventually some  Trash
}

pred prop5 {

}

pred prop6 {
 	always (all f:Trash | after f in Trash)
}

pred prop7 {
	 eventually some Protected
}

pred prop8 {
	
  	
}

pred prop9 {
	always no (Protected & Trash)
}

pred prop10 {
	always Protected' = Protected
}

pred prop11 {
 	always (File-Protected) in Protected'

}

pred prop12 {

}

pred prop13 {
	all f:File |  (f in Trash) implies  once (f not in Trash)
}

pred prop14 {
	always (all f:Protected |  some (f & Trash) implies no (Protected' & f) )
}

pred prop15 {
	always (all f:File | eventually f in Trash  )
}

pred prop16 {

}

pred prop17 {
	always (all f:File | f in Trash implies after  f not in File)
}

pred prop18 {
 	always (all f:Protected | after f not in Protected implies f in Trash)
}

pred prop19 {
	always ( all f:Protected  | f in Protected until  f in Trash )
}

pred prop20_2 {
 	always (all f:File | f in Trash since  (f not in Protected) )
}

pred prop20 {
	always all t : Trash | (t in Trash) since (t not in Protected)
}

// Original hidden exercise declarations:
//SECRET
pred prop1o {
	no Trash+Protected
}

//SECRET
pred prop2o {
	no File and some File'
}

//SECRET
pred prop3o {
	always some File
}

//SECRET
pred prop4o {
	eventually some Trash
}

//SECRET
pred prop5o {
	eventually (some f:File | f not in File')
}

//SECRET
pred prop6o {
	always Trash in Trash'
}

//SECRET
pred prop7o {
	eventually some Protected
}

//SECRET
pred prop8o {
	always (all f:link.File | eventually f in Trash)
}

//SECRET
pred prop9o {
	always no Protected & Trash	
}

//SECRET
pred prop10o {
	always Protected = Protected'	
}

//SECRET
pred prop11o {
	always File-Protected in Protected'
}

//SECRET
pred prop12o {
	eventually (some f:Trash | always f in Trash)
}

//SECRET
pred prop13o {
	always (all f:Trash | once f not in Trash)
}

//SECRET
pred prop14o {
	always (all f:Trash&Protected | f not in Protected')
}

//SECRET
pred prop15o {
	always (all f:File | eventually f in Trash)
}

//SECRET
pred prop16o {
	always (all f:Protected | historically f in Protected)
}

//SECRET
pred prop17o {
	always (no Trash&File')
}

//SECRET
pred prop18o {
	always all f : Protected | f in Trash releases f in Protected
}

//SECRET
pred prop19o {
	always all f : Protected | f in Protected until f in Trash
}

//SECRET
pred prop20o {
	always (all f:Trash | not (f not in Trash triggered f in Protected))
}

//SECRET
abstract one sig RejectedBy {}

//SECRET
sig RejectedByOracle extends RejectedBy {}

//SECRET
sig RejectedBySolution extends RejectedBy {}

//SECRET
check prop1Ok { ((some RejectedByOracle iff (prop1 and not prop1o))) implies (prop1o iff prop1) }

//SECRET
check prop2Ok { ((some RejectedByOracle iff (prop2 and not prop2o))) implies (prop2o iff prop2) }

//SECRET
check prop3Ok { ((some RejectedByOracle iff (prop3 and not prop3o))) implies (prop3o iff prop3) }

//SECRET
check prop4Ok { ((some RejectedByOracle iff (prop4 and not prop4o))) implies (prop4o iff prop4) }

//SECRET
check prop5Ok { ((some RejectedByOracle iff (prop5 and not prop5o))) implies (prop5o iff prop5) }

//SECRET
check prop6Ok { ((some RejectedByOracle iff (prop6 and not prop6o))) implies (prop6o iff prop6) }

//SECRET
check prop7Ok { ((some RejectedByOracle iff (prop7 and not prop7o))) implies (prop7o iff prop7) }

//SECRET
check prop8Ok { ((some RejectedByOracle iff (prop8 and not prop8o))) implies (prop8o iff prop8) }

//SECRET
check prop9Ok { ((some RejectedByOracle iff (prop9 and not prop9o))) implies (prop9o iff prop9) }

//SECRET
check prop10Ok { ((some RejectedByOracle iff (prop10 and not prop10o))) implies (prop10o iff prop10) } for 3

//SECRET
check prop11Ok { ((some RejectedByOracle iff (prop11 and not prop11o))) implies (prop11o iff prop11) } for 3

//SECRET
check prop12Ok { ((some RejectedByOracle iff (prop12 and not prop12o))) implies (prop12o iff prop12) } for 3

//SECRET
check prop13Ok { ((some RejectedByOracle iff (prop13 and not prop13o))) implies (prop13o iff prop13) } for 3

//SECRET
check prop14Ok { ((some RejectedByOracle iff (prop14 and not prop14o))) implies (prop14o iff prop14) } for 3

//SECRET
check prop15Ok { ((some RejectedByOracle iff (prop15 and not prop15o))) implies (prop15o iff prop15) } for 3

//SECRET
check prop16Ok { ((some RejectedByOracle iff (prop16 and not prop16o))) implies (prop16o iff prop16) } for 3

//SECRET
check prop17Ok { ((some RejectedByOracle iff (prop17 and not prop17o))) implies (prop17o iff prop17) } for 3

//SECRET
check prop18Ok { ((some RejectedByOracle iff (prop18 and not prop18o))) implies (prop18o iff prop18) } for 3

//SECRET
check prop19Ok { ((some RejectedByOracle iff (prop19 and not prop19o))) implies (prop19o iff prop19) } for 3

//SECRET
check prop20Ok { ((some RejectedByOracle iff (prop20 and not prop20o))) implies (prop20o iff prop20) } for 3

// Only this invariant is classified by the following commands:
pred ODD_student { prop20 }
pred ODD_oracle { prop20o }
pred ODD_context { ((some RejectedByOracle iff (prop20 and not prop20o))) }
run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
