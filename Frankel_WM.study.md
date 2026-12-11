# Frankel, The Geometry of Physics (3rd ed.), study model: study order

23 records, each after everything it rests on.

1. **smooth map (Euclidean)**: (1.1) A map F from an open subset of R^n to R^m is smooth when each of its m component functions has continuous partial derivatives of every order.
   - needs: nothing in this model
2. **differential (Euclidean)**: (1.1) The differential of a smooth map F at a point p, written dF_p or F_*, is the linear map from R^n to R^m whose matrix is the Jacobian (the partial derivatives of F at p). It sends a vector v to the velocity at p of F applied to the line p + tv.
   - needs: 1 smooth map (Euclidean)
3. *claim*: (1.1) Implicit function theorem: let F be a smooth map from an open subset of R^N to R^r. If at a point p the r-by-r part of the Jacobian belonging to some r of the variables is invertible, then near p the level set F = F(p) is the graph of a smooth function giving those r variables in terms of the other N - r.
   - needs: 1 smooth map (Euclidean), 2 differential (Euclidean)
4. **regular value**: (1.1) A point c of R^m is a regular value of a smooth map F from an open subset of R^N to R^m when the differential of F is onto (has rank m) at every point p with F(p) = c. Points that are not values of F at all count as regular.
   - needs: 1 smooth map (Euclidean), 2 differential (Euclidean)
5. **submanifold of Euclidean space**: (1.1) A subset M of R^N is an n-dimensional submanifold when every point of M has an open neighbourhood in R^N within which M is the graph of a smooth map expressing some N - n of the coordinates in terms of the other n.
   - needs: 1 smooth map (Euclidean)
6. *claim*: (1.1) Regular value theorem: if c is a regular value of a smooth map F from an open subset of R^N to R^r and the level set F^-1(c) is not empty, then F^-1(c) is a submanifold of R^N of dimension N - r.
   - needs: 3 Implicit function theorem, 4 regular value, 5 submanifold of Euclidean space
7. *claim*: (1.1) Example: the sphere S^n, the points x of R^(n+1) with |x|^2 = 1, is an n-dimensional submanifold of R^(n+1), because the differential of x -> |x|^2 is 2x (as a row), which is non-zero at every point of the sphere, so 1 is a regular value.
   - needs: 6 Regular value theorem
8. *claim*: (1.1) Non-example: the double cone x^2 + y^2 - z^2 = 0 in R^3 is not a 2-dimensional submanifold near the origin. Removing the origin from a small piece around it leaves two separate pieces, which cannot happen to a disc with one point removed. The regular value theorem says nothing here, since the differential of x^2 + y^2 - z^2 is zero at the origin.
   - needs: 5 submanifold of Euclidean space, 4 regular value
9. **chart**: (1.2) A chart on a set M is a one-to-one map phi from a subset U of M onto an open subset of R^n. The components x^1, ..., x^n of phi are local coordinates on U.
   - needs: nothing in this model
10. **smooth atlas**: (1.2) A smooth atlas of dimension n on M is a collection of charts whose domains cover M such that, wherever two charts phi and psi overlap, the transition map psi composed with phi-inverse, between open subsets of R^n, is a smooth map.
   - needs: 1 smooth map (Euclidean), 9 chart
11. **manifold**: (1.2) An n-dimensional smooth manifold is a set M with a maximal smooth atlas of dimension n, such that the topology the charts give M is Hausdorff and has a countable basis.
   - needs: 9 chart, 10 smooth atlas
12. *claim*: (1.2) Every n-dimensional submanifold of R^N is an n-dimensional manifold: projecting each local graph onto its n free coordinates gives charts, and their transition maps are smooth.
   - needs: 5 submanifold of Euclidean space, 10 smooth atlas, 11 manifold
13. *claim*: (1.2) Example: two charts cover the sphere S^n, the stereographic projections from the north and south poles onto R^n, and on R^n minus the origin the transition map between them is x -> x / |x|^2, which is smooth there.
   - needs: 7 example: the sphere S^n, the points x of R^(n+1)…, 12 Every n-dimensional submanifold of R^N is an…, 10 smooth atlas
14. **smooth map (manifolds)**: (1.2) A map F from a manifold M to a manifold W is smooth when, for every chart phi of M and psi of W, the coordinate expression psi composed with F composed with phi-inverse is smooth where it is defined.
   - needs: 9 chart, 11 manifold
15. **tangent vector**: (1.3) A tangent vector to a manifold M at a point p is an equivalence class of smooth curves through p (smooth maps from an interval into M), two curves being equivalent when their velocity components at p agree in one chart, and so in every chart.
   - needs: 1 smooth map (Euclidean), 14 smooth map (manifolds), 9 chart, 11 manifold
16. **tangent space**: (1.3) The tangent space T_pM is the set of tangent vectors to M at p, made into a vector space by adding and scaling velocity components in a chart.
   - needs: 9 chart, 15 tangent vector
17. *claim*: (1.3) In local coordinates x^1, ..., x^n near p, the velocities of the coordinate lines, written d/dx^i, form a basis of T_pM. So T_pM has dimension n and every tangent vector is v = v^i d/dx^i, summed over i.
   - needs: 16 tangent space
18. *claim*: (1.3) Transformation law: if y^1, ..., y^n are other coordinates near p, the components of the same tangent vector are related by v'^j = (dy^j/dx^i) v^i, summed over i. The components change with the Jacobian of the change of coordinates, while the vector itself does not change.
   - needs: 17 In local coordinates x^1, ..., x^n near p, the…
19. **differential (manifolds)**: (1.3) The differential F_* at p of a smooth map F from M to W sends the tangent vector of a curve c through p to the tangent vector of the curve F composed with c, through F(p). It is a linear map from the tangent space T_pM to the tangent space T_F(p)W.
   - needs: 1 smooth map (Euclidean), 14 smooth map (manifolds), 15 tangent vector, 16 tangent space
20. *claim*: (1.3) In coordinates x on M and y on W, the matrix of F_* is the Jacobian dy^a/dx^i of the coordinate expression of F, so F_* generalises the Euclidean differential.
   - needs: 19 differential (manifolds), 17 In local coordinates x^1, ..., x^n near p, the…, 2 differential (Euclidean)
21. *claim*: (1.3) Chain rule: for smooth maps F from M to W and G from W to V, (G composed with F)_* = G_* composed with F_* at every point.
   - needs: 19 differential (manifolds)
22. **immersion and submersion**: (1.3) A smooth map F is an immersion at p when its differential F_* at p is one-to-one, and a submersion at p when it is onto.
   - needs: 1 smooth map (Euclidean), 14 smooth map (manifolds), 2 differential (Euclidean), 19 differential (manifolds)
23. *claim*: (1.3) Example: the map t -> (t^2, t^3) from R to R^2 is smooth and one-to-one but is not an immersion at t = 0, since its velocity (2t, 3t^2) is zero there; its image has a cusp at the origin.
   - needs: 22 immersion and submersion, 20 In coordinates x on M and y on W, the matrix of…
