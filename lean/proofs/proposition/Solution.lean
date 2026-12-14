-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.StatisticalMechanics.ElongatedTriangularDualCoordination

open D5.S3.StatisticalMechanics.ElongatedTriangularDualCoordination

private def cemDVertexEquiv : CemDVertex ≃ Vertex where
  toFun
    | .S m k => .S m k
    | .U m k => .U m k
    | .D m k => .D m k
  invFun
    | .S m k => .S m k
    | .U m k => .U m k
    | .D m k => .D m k
  left_inv := by intro v; cases v <;> rfl
  right_inv := by intro v; cases v <;> rfl

private def cemDIso : cemDGraph ≃g graph where
  toEquiv := cemDVertexEquiv
  map_rel_iff' := by intro u v; cases u <;> cases v <;> rfl

private theorem cemDDistance_eq (v : CemDVertex) :
    distance (cemDVertexEquiv v) = cemDGraph.dist cemDRoot v := by
  change graph.dist (cemDIso cemDRoot) (cemDIso v) = _
  rw [SimpleGraph.dist_eq_sInf, SimpleGraph.dist_eq_sInf]
  congr 1
  ext length
  constructor
  · rintro ⟨w,rfl⟩
    have hroot : cemDIso.symm (cemDIso cemDRoot) = cemDRoot := cemDIso.symm_apply_apply _
    have hv : cemDIso.symm (cemDIso v) = v := cemDIso.symm_apply_apply _
    exact ⟨(w.map cemDIso.symm.toHom).copy hroot hv, by simp⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w.map cemDIso.toHom, by simp⟩

private theorem cemDShell_eq (n : ℕ) : cemDShell n = a n := by
  have hImage : (cemDVertexEquiv '' {v | cemDGraph.dist cemDRoot v = n}) =
      {v | distance v = n} := by
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa only [cemDDistance_eq] using hu
    · intro hv
      refine ⟨cemDVertexEquiv.symm v, ?_, cemDVertexEquiv.apply_symm_apply v⟩
      rwa [← cemDDistance_eq, cemDVertexEquiv.apply_symm_apply]
  unfold cemDShell a
  rw [← hImage]
  exact (Set.ncard_image_of_injective _ cemDVertexEquiv.injective).symm

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  have hSeries : (PowerSeries.mk fun n => (cemDShell n : ℤ)) =
      (PowerSeries.mk fun n => (a n : ℤ)) :=
    congrArg (fun f : ℕ → ℤ => PowerSeries.mk f)
      (funext fun n => congrArg (fun k : ℕ => (k : ℤ)) (cemDShell_eq n))
  rw [hSeries]
  exact result
