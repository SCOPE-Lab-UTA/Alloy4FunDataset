// Submission bZaM5sBDyQhZTHp9k; model socialMedia_v2; target inv7
// Original bounds: for 4.
// The exact original comparison context, including feedback instrumentation, is preserved.
sig User {
	follows : set User,
	sees : set Photo,
	posts : set Photo,
	suggested : set User
}

sig Influencer extends User {}

sig Photo {
	date : one Day
}
sig Ad extends Photo {}

sig Day {}
// Specify the following properties.
// You can check their correctness with the different commands and
// when specifying each property you can assume all the previous ones to be true.

pred inv1 {
	// Every image is posted by one user.
	all y : Photo | some x : User | x -> y in posts 
    
	all y : Photo | some x : User | x in posts.y 
	all y : Photo | some x : User | y in x.posts 
  	
  	all x, z : User, y : Photo | x -> y in posts and z -> y in posts implies x = z

  
	all y : Photo | one x : User | x -> y in posts
  
  
 	all y : Photo | one posts.y
  
}
 

pred inv2 {
	// Users cannot follow themselves.
	all x : User | not(x -> x in follows)
  
  	
  	no x : User | x -> x in follows
}


pred inv3 {
  	all x : User , y : Photo | x -> y in sees implies y in Ad or some z : User | z -> y in posts and x -> z in follows
  
    all x : User , y : Photo | x -> y in sees implies y in Ad or 
  	some (posts.y & x.follows)
  
	// Users can see ads posted by everyone, 
	// but only see non ads posted by followed users.

}


pred inv4 {
	all x: User, y: Ad, z: Photo | (x -> y in posts) implies (x -> z in posts implies z in Ad)
  
	// If a user posts an ad then all its posts should be labeled as ads. 

}


pred inv5 {
  	all x: Influencer, y: User | x != y implies y -> x in follows
	// Influencers are followed by everyone else.

}


pred inv6 {
  	all x: Influencer, d: Day | some p: Photo | x -> p in posts and p.date = d
	// Influencers post every day.
}

pred inv7 {
    all x: User, z: User | 
        (z in x.suggested) implies (
            some y: User | (y in x.follows) and (z in y.follows) and not (z in x.follows) and (x != z)
        )
    
    
    all x: User, z: Influencer | 
        (z in x.suggested) implies (
            some y: User | (y in x.follows) and (z in y.follows) and not (z in x.follows)
        )
}



pred inv8 {
	all x,y: User, a: Ad | y -> a in posts and x -> a in sees implies ( x -> y in follows or x -> y in suggested )  
 
	// A user only sees ads from followed or suggested users.

}

// Original hidden exercise declarations:
//SECRET
abstract one sig RejectedBy {}

//SECRET
sig ThisShouldBeRejected, ThisShouldBeAccepted extends RejectedBy {}

//SECRET
let verify[s,o] { (some ThisShouldBeRejected iff (s and not o)) implies (s iff o) }

//SECRET
let verifypre[p,s,o] { (some ThisShouldBeRejected iff (s and not o)) and p implies (s iff o) }

//SECRET
pred inv1o {
	all p : Photo | one posts.p
}

//SECRET
check inv1 {
	verifypre[no follows+sees+suggested,inv1,inv1o]
} for 3 

//SECRET
pred inv2o {
	all p : User | p not in p.follows
}

//SECRET
check inv2 {
	verifypre[inv1o and no sees+suggested,inv2,inv2o]
} for 3

//SECRET
pred inv3o {
	all p : User | p.sees - Ad in p.follows.posts
}

//SECRET
check inv3 {
	verifypre[inv1o and inv2o and no suggested,inv3,inv3o]
} for 3

//SECRET
pred inv4o {
		all u : posts.Ad | u.posts in Ad
}

//SECRET
check inv4 {
	verifypre[inv1o and inv2o and inv3o and no suggested,inv4,inv4o]
} for 3

//SECRET
pred inv5o {
	all i : Influencer | follows.i = User - i
}

//SECRET
check inv5 {
	verifypre[inv1o and inv2o and inv3o and inv4o and no suggested,inv5,inv5o]
} for 3

//SECRET
pred inv6o {
	all i : Influencer, d : Day | some i.posts & date.d
}

//SECRET
check inv6 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and no suggested,inv6,inv6o]
} for 3

//SECRET
pred inv7o {
	all u : User | u.suggested = u.follows.follows - u.follows - u
}

//SECRET
check inv7 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and inv6o,inv7,inv7o]
} for 4

//SECRET
pred inv8o {
	all u : User, p : u.sees & Ad | p in u.(follows+suggested).posts	
}

//SECRET
check inv8 {
	verifypre[inv1o and inv2o and inv3o and inv4o and inv5o and inv6o and inv7o,inv8,inv8o]
} for 3

// Only this invariant is classified by the following commands:
pred ODD_student { inv7 }
pred ODD_oracle { inv7o }
pred ODD_context { (some ThisShouldBeRejected iff ((inv7) and not (inv7o))) and (inv1o and inv2o and inv3o and inv4o and inv5o and inv6o) }
run ODD_feasible { ODD_context } for 4
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 4
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 4
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 4
