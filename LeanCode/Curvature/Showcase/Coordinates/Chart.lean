import Curvature.Showcase.Statement

/-!
# The coordinate calculus of the showcase in a chart

`LocalMetric` defines the Christoffel symbols, the curvature and covariant derivatives by sums over
components, with derivatives within the domain `U` of the coordinates. The library defines the same
objects (`Chart.christoffel`, `Chart.curvature`, `Chart.ricci`, `Chart.covJet`) by continuous linear
maps, with the derivatives of a form field `G` that is smooth on an open set `W`. The two agree at
every point of `U ∩ W` if `G` has the components of the local metric on `U ∩ W`, for metrics of any
signature. The domain `U` only needs unique derivatives at these points. Hence `U` can be open, or a
slab `[0,T] × U'` with both caps, where `G` is an open extension of the metric.
-/

open Set Filter Module
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Showcase.LocalMetric

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The form field `G`, smooth on the open set `W`, has the components of the local metric `P` in
the basis `b` at all points of `P.U ∩ W`. -/
structure Expresses (P : LocalMetric ι V) (b : Basis ι ℝ V) (G : V → Chart.Form V) (W : Set V) :
    Prop where
  metric : Chart.IsMetricOn G W
  unique : ∀ x ∈ P.U ∩ W, UniqueDiffWithinAt ℝ P.U x
  basis : ∀ i, P.e i = b i
  entries : ∀ x ∈ P.U ∩ W, ∀ i j, P.g x i j = G x (b i) (b j)

variable {P : LocalMetric ι V} {b : Basis ι ℝ V} {G : V → Chart.Form V} {W : Set V} {x : V} {r : ℕ}

/-- The case of a domain with unique derivatives, such as a slab with both caps. -/
theorem Expresses.of_unique (hG : Chart.IsMetricOn G W) (hU : UniqueDiffOn ℝ P.U)
    (hb : ∀ i, P.e i = b i) (he : ∀ x ∈ P.U ∩ W, ∀ i j, P.g x i j = G x (b i) (b j)) :
    P.Expresses b G W :=
  ⟨hG, fun x hx => hU x hx.1, hb, he⟩

/-- The case of an open set of coordinates. -/
theorem Expresses.of_subset (hG : Chart.IsMetricOn G W) (hW : W ⊆ P.U) (hb : ∀ i, P.e i = b i)
    (he : ∀ x ∈ W, ∀ i j, P.g x i j = G x (b i) (b j)) : P.Expresses b G W :=
  ⟨hG, fun _ hx => (hG.isOpen.uniqueDiffWithinAt hx.2).mono hW, hb, fun x hx => he x hx.2⟩

theorem Expresses.mono (h : P.Expresses b G W) {W' : Set V} (ho : IsOpen W') (hs : W' ⊆ W) :
    P.Expresses b G W' :=
  ⟨h.metric.mono ho hs, fun x hx => h.unique x ⟨hx.1, hs hx.2⟩, h.basis,
    fun x hx => h.entries x ⟨hx.1, hs hx.2⟩⟩

/-- A partial derivative is a derivative of any function that agrees on `P.U ∩ W`. -/
theorem Expresses.d_congr (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) {f F : V → ℝ}
    (hf : EqOn f F (P.U ∩ W)) (hF : DifferentiableAt ℝ F x) (i : ι) :
    P.d i f x = fderiv ℝ F x (b i) := by
  have he : f =ᶠ[𝓝[P.U] x] F := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (h.metric.isOpen.mem_nhds hx.2)] with y hU hy using hf ⟨hU, hy⟩
  have hd := (hF.hasFDerivAt.hasFDerivWithinAt (s := P.U)).congr_of_eventuallyEq he (hf hx)
  rw [d, hd.fderivWithin (h.unique x hx), h.basis]

/-- A component `L ∘ A` of a smooth field `A` is differentiated by differentiating `A`. -/
theorem Expresses.d_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) {f : V → ℝ} {A : V → X} (L : X →L[ℝ] ℝ)
    (hf : ∀ y ∈ P.U ∩ W, f y = L (A y)) (hA : ContDiffOn ℝ ∞ A W) (i : ι) :
    P.d i f x = L (fderiv ℝ A x (b i)) := by
  have ha := (hA.contDiffAt (h.metric.isOpen.mem_nhds hx.2)).differentiableAt (by simp)
  rw [h.d_congr hx (F := L ∘ A) hf (L.differentiableAt.comp x ha)]
  exact congrArg (fun B : V →L[ℝ] ℝ => B (b i)) (L.hasFDerivAt.comp x ha.hasFDerivAt).fderiv

theorem Expresses.d_metric (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) (i j l : ι) :
    P.d i (fun y => P.g y j l) x = fderiv ℝ G x (b i) (b j) (b l) :=
  h.d_clm hx ((ContinuousLinearMap.apply ℝ ℝ (b l)).comp
    (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (b j))) (fun y hy => h.entries y hy j l)
    h.metric.smooth i

variable [Fintype ι]

theorem repr_apply (b : Basis ι ℝ V) (L : V →L[ℝ] V) (v : V) (m : ι) :
    b.repr (L v) m = ∑ a, b.repr (L (b a)) m * b.repr v a := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    mul_comm]

theorem apply_update (b : Basis ι ℝ V) (B : V [×r]→L[ℝ] ℝ) (u : Fin r → ι) (s : Fin r) (w : V) :
    B (Function.update (b ∘ u) s w) = ∑ m, b.repr w m * B (b ∘ Function.update u s m) := by
  have he := congrArg (B.toMultilinearMap.toLinearMap (b ∘ u) s) (b.sum_repr w)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  rw [show B (Function.update (b ∘ u) s w) = B.toMultilinearMap.toLinearMap (b ∘ u) s w from rfl,
    ← he]
  exact Finset.sum_congr rfl fun m _ => by rw [Function.comp_update]; rfl

variable [DecidableEq ι]

theorem Expresses.gram_eq (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) :
    P.g x = Chart.gram (G x) b := by
  ext i j
  rw [h.entries x hx, Chart.gram_apply]

variable [FiniteDimensional ℝ V]

/-- The Christoffel symbols are the components of the Levi-Civita coefficients. -/
theorem Expresses.Γ_eq (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) (m i j : ι) :
    P.Γ m i j x = b.repr (Chart.christoffel G x (b i) (b j)) m := by
  rw [h.metric.coord_inverse_gram hx.2 b, Γ, Finset.mul_sum, h.gram_eq hx]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.metric.christoffel_lower hx.2, h.d_metric hx, h.d_metric hx, h.d_metric hx]
  ring

theorem Expresses.d_Γ (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) (n m i j : ι) :
    P.d n (P.Γ m i j) x = b.repr (fderiv ℝ (Chart.christoffel G) x (b n) (b i) (b j)) m := by
  letI := FiniteDimensional.complete ℝ V
  exact h.d_clm hx ((LinearMap.toContinuousLinearMap (b.coord m)).comp
    ((ContinuousLinearMap.apply ℝ V (b j)).comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) (b i))))
    (fun y hy => h.Γ_eq hy m i j) h.metric.smooth_christoffel n

/-- The Riemann curvature is given by the components of the curvature operator. -/
theorem Expresses.R_eq (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) (m l i j : ι) :
    P.R m l i j x =
      b.repr (Chart.curvatureOp (Chart.christoffel G) x (b i) (b j) (b l)) m := by
  rw [Chart.curvatureOp_apply, R, h.d_Γ hx, h.d_Γ hx]
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply, h.Γ_eq hx,
    Finset.sum_sub_distrib]
  rw [repr_apply b (Chart.christoffel G x (b i)), repr_apply b (Chart.christoffel G x (b j))]
  ring

/-- The Riemann tensor with four lower indices. The pair symmetry of the curvature turns the order
of the slots of `LocalMetric.Riem` into the one of `Chart.curvature`. -/
theorem Expresses.Riem_eq (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) (a : Fin 4 → ι) :
    P.Riem x a = Chart.curvature G x (b ∘ a) := by
  letI := FiniteDimensional.complete ℝ V
  change _ = Chart.curvatureValue G x (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3))
  rw [h.metric.pair_symmetry hx.2, Chart.curvatureValue, h.metric.symm x hx.2, Riem]
  simp only [h.entries x hx, h.R_eq hx]
  conv_rhs => rw [← b.sum_repr (Chart.curvatureOp (Chart.christoffel G) x (b (a 2)) (b (a 3))
    (b (a 1)))]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The Ricci tensor. The symmetry of the Ricci tensor turns the order of the slots of
`LocalMetric.Ric` into the one of `Chart.ricci`. -/
theorem Expresses.Ric_eq (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) (a : Fin 2 → ι) :
    P.Ric x a = Chart.ricci G x (b (a 0)) (b (a 1)) := by
  letI := FiniteDimensional.complete ℝ V
  rw [h.metric.ricci_symm hx.2, Chart.ricci_apply, ← Chart.traceL_apply, Chart.traceL_eq_sum _ b,
    Ric]
  exact Finset.sum_congr rfl fun i _ => h.R_eq hx _ _ _ _

/-- The covariant derivative of a tensor with the components of a smooth field `A`. -/
theorem Expresses.nabla_eq (h : P.Expresses b G W) {T : V → (Fin r → ι) → ℝ}
    {A : V → V [×r]→L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A W)
    (hT : ∀ y ∈ P.U ∩ W, ∀ a, T y a = A y (b ∘ a)) (hx : x ∈ P.U ∩ W) (a : Fin (r + 1) → ι) :
    P.nabla T x a = Chart.covDeriv (Chart.christoffel G) A x (b ∘ a) := by
  have hd : P.d (a 0) (fun y => T y (Fin.tail a)) x = fderiv ℝ A x (b (a 0)) (b ∘ Fin.tail a) :=
    h.d_clm hx (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V) ℝ (b ∘ Fin.tail a))
      (fun y hy => hT y hy _) hA (a 0)
  rw [Chart.covDeriv_apply, nabla, hd]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun s _ => ?_)
  change _ = A x (Function.update (b ∘ Fin.tail a) s
    (Chart.christoffel G x (b (a 0)) (b (a s.succ))))
  rw [apply_update]
  exact Finset.sum_congr rfl fun m _ => by rw [h.Γ_eq hx, hT x hx]

/-- All covariant derivatives of a tensor with the components of a smooth field `A`. -/
theorem Expresses.nablas_eq (h : P.Expresses b G W) {T : V → (Fin r → ι) → ℝ}
    {A : V → V [×r]→L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A W)
    (hT : ∀ y ∈ P.U ∩ W, ∀ a, T y a = A y (b ∘ a)) (j : ℕ) :
    ∀ x ∈ P.U ∩ W, ∀ a, P.nablas T j x a =
      Chart.covJet (Chart.christoffel G) A j x (b ∘ a) := by
  letI := FiniteDimensional.complete ℝ V
  induction j with
  | zero => exact hT
  | succ j ih =>
    exact fun x hx a => h.nabla_eq
      (Chart.contDiffOn_covJet h.metric.isOpen h.metric.smooth_christoffel hA j) ih hx a

/-- The derivatives of the Riemann tensor are the curvature jets of the library. -/
theorem Expresses.nablas_Riem (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) (j : ℕ)
    (a : Fin (4 + j) → ι) : P.nablas P.Riem j x a = Chart.curvatureJet G j x (b ∘ a) := by
  letI := FiniteDimensional.complete ℝ V
  exact h.nablas_eq h.metric.smooth_curvature (fun _ hy a => h.Riem_eq hy a) j x hx a

/-- The derivatives of the Ricci tensor are the Ricci jets of the library. -/
theorem Expresses.nablas_Ric (h : P.Expresses b G W) (hx : x ∈ P.U ∩ W) (j : ℕ)
    (a : Fin (2 + j) → ι) : P.nablas P.Ric j x a =
      Chart.covJet (Chart.christoffel G) (Chart.covTwo (E := V) ∘ Chart.ricci G) j x (b ∘ a) := by
  letI := FiniteDimensional.complete ℝ V
  exact h.nablas_eq ((Chart.covTwo (E := V)).contDiff.comp_contDiffOn h.metric.smooth_ricci)
    (fun _ hy a => h.Ric_eq hy a) j x hx a

end Curvature.Showcase.LocalMetric
