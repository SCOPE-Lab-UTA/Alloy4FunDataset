/* 
Each node as a set of outgoing edges, representing a directed graph without multiple edged.
*/
sig Node {
	adj : set Node
}

/*
The graph is undirected, ie, edges are symmetric.
http://mathworld.wolfram.com/UndirectedGraph.html
*/
pred undirected {
    
    all n: Node | all m: n.adj | n in m.adj
}

pred oriented {
    
    all n: Node | all m: n.adj | not (n in m.adj)
}

pred acyclic {
    
    no n: Node | n in n.^adj
}

pred complete {
    
    all n, m: Node | m in n.adj
}

pred noLoops {
    
    no n: Node | n in n.adj
}

pred weaklyConnected {
    
    all n, m: Node | m in n.^adj + n.adj
}

pred stonglyConnected {
    
    all n, m: Node | m in n.^adj
}

pred transitive {
    
    all n, m, o: Node | (n in m.adj and m in o.adj) implies n in o.adj
}

//SECRET
pred undirectedO {
	adj = ~adj
}

//SECRET
pred orientedO {
	no adj & ~adj
}

//SECRET
pred acyclicO {
	all n : Node | n not in n.^adj
}

//SECRET
pred completeO {
	adj = Node -> Node
}

//SECRET
pred noLoopsO {
	no adj & iden
}

//SECRET
pred weaklyConnectedO {
	all n:Node | Node = n.*(adj+~adj)
}

//SECRET
pred stonglyConnectedO {
	all n:Node | Node = n.*adj
}

//SECRET
pred transitiveO {
	adj = ^adj
}

// --- Output Directed Debugging (ODD) Comparisons ---
pred ODD_student { weaklyConnected }
pred ODD_oracle { weaklyConnectedO }
pred ODD_context { }

run ODD_feasible { ODD_context } for 3
run ODD_under { ODD_context and ODD_student and not ODD_oracle } for 3
run ODD_over { ODD_context and not ODD_student and ODD_oracle } for 3
check ODD_correct { ODD_context implies (ODD_student iff ODD_oracle) } for 3
