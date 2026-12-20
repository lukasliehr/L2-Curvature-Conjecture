import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Substitution along continuous paths

Lemma 20.8, `st:fd022-1:path-substitution`, part04.tex lines 5559–5615.
The time variable is only continuous. Compactness gives a single spatial
neighbourhood and a uniform bound along the graph of any admissible path.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Curvature.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Paths whose graph stays inside the domain of the field. -/
def pathDomain (a b : ℝ) (U : Set (ℝ × E)) : Set C(Icc a b, E) :=
  {p | ∀ t : Icc a b, ((t : ℝ), p t) ∈ U}

/-- On admissible paths the field is evaluated at the moving point.
`mkD` provides a total function for the Fréchet derivative. -/
def substitute (a b : ℝ) (G : ℝ × E → F) (p : C(Icc a b, E)) : C(Icc a b, F) :=
  ContinuousMap.mkD (fun t => G (t, p t)) 0

variable {a b : ℝ} {U : Set (ℝ × E)} {p : C(Icc a b, E)} {G : ℝ × E → F}

/-- A common spatial neighbourhood for all times along the path. -/
theorem graph_tube (hU : IsOpen U) (hp : p ∈ pathDomain a b U)
    (hG : ContinuousOn G U) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ t : Icc a b, ∀ x ∈ ball (p t) r,
      ((t : ℝ), x) ∈ U ∧ ‖G (t, x) - G (t, p t)‖ < ε := by
  let L : E × Icc a b → ℝ × E := fun q => (q.2, p q.2 + q.1)
  have hc : Continuous L := by unfold L; fun_prop
  have hc₀ : Continuous (fun q : E × Icc a b => G (q.2, p q.2)) :=
    hG.comp_continuous (f := fun q : E × Icc a b => ((q.2 : ℝ), p q.2))
      (by fun_prop) fun q => hp q.2
  have hd : ContinuousOn (fun q : E × Icc a b => ‖G (L q) - G (q.2, p q.2)‖) (L ⁻¹' U) :=
    ((hG.comp hc.continuousOn (fun _ hx => hx)).sub hc₀.continuousOn).norm
  have ho := hd.isOpen_inter_preimage (hU.preimage hc) (isOpen_Iio (a := ε))
  have hs : ({0} : Set E) ×ˢ (univ : Set (Icc a b)) ⊆
      (L ⁻¹' U) ∩ {q | ‖G (L q) - G (q.2, p q.2)‖ < ε} := by
    rintro ⟨z, t⟩ ⟨(rfl : z = 0), _⟩
    simp [L, hp t, hε]
  obtain ⟨V, W, hV, _, h₀, hW, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h₀ (mem_singleton _)))
  refine ⟨r, hr, ?_⟩
  intro t x hx
  have hmem : x - p t ∈ V := hball (by simpa [mem_ball, dist_eq_norm] using hx)
  have h := hsub (a := (x - p t, t)) ⟨hmem, hW (mem_univ t)⟩
  simpa [L, add_sub_cancel] using h

theorem substitute_apply (hG : ContinuousOn G U) (hp : p ∈ pathDomain a b U)
    (t : Icc a b) : substitute a b G p t = G (t, p t) := by
  have h : Continuous (fun t : Icc a b => G (t, p t)) :=
    hG.comp_continuous (f := fun t : Icc a b => ((t : ℝ), p t))
      (continuous_subtype_val.prodMk p.continuous) hp
  rw [substitute, ContinuousMap.mkD_of_continuous h]
  rfl

theorem isOpen_pathDomain (a b : ℝ) (hU : IsOpen U) : IsOpen (pathDomain a b U) := by
  refine Metric.isOpen_iff.mpr fun p hp => ?_
  obtain ⟨r, hr, h⟩ := graph_tube hU hp (continuousOn_const (c := (0 : ℝ))) zero_lt_one
  refine ⟨r, hr, fun q hq t => (h t (q t) ?_).1⟩
  rw [mem_ball, dist_eq_norm] at hq ⊢
  exact ((q - p).norm_coe_le_norm t).trans_lt hq

theorem continuousOn_substitute (a b : ℝ) (hG : ContinuousOn G U) :
    ContinuousOn (substitute a b G) (pathDomain a b U) := by
  refine ContinuousMap.continuousOn_mkD_of_uncurry _ _ ?_
  exact hG.comp (f := fun q : C(Icc a b, E) × Icc a b => ((q.2 : ℝ), q.1 q.2))
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_eval).continuousOn
    (fun q hq => hq.1 q.2)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

section Coefficient

variable {J : Type*} [TopologicalSpace J] [CompactSpace J]

/-- Apply a path of bounded operators to an increment path. -/
def pathOperator (B : C(J, E →L[ℝ] F)) : C(J, E) →L[ℝ] C(J, F) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun t => B t (h t), B.continuous.clm_apply h.continuous⟩
      map_add' := fun h k => ContinuousMap.ext fun t => map_add (B t) (h t) (k t)
      map_smul' := fun c h => ContinuousMap.ext fun t => map_smul (B t) c (h t) }
    ‖B‖ fun h => (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      ((B t).le_opNorm (h t)).trans (mul_le_mul (B.norm_coe_le_norm t)
        (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg B))

theorem norm_pathOperator_le (B : C(J, E →L[ℝ] F)) : ‖pathOperator B‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun h =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      ((B t).le_opNorm (h t)).trans (mul_le_mul (B.norm_coe_le_norm t)
        (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg B))

/-- The coefficient-to-operator assignment, obtained by currying the
bounded bilinear pointwise action on a pair of continuous paths. -/
def coefficientMap :=
  IsBoundedBilinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (E := C(J, E →L[ℝ] F)) (F := C(J, E)) (G := C(J, F))
    (f := fun p => pathOperator p.1 p.2)
    { add_left := fun _ _ _ => ContinuousMap.ext fun _ => rfl
      smul_left := fun _ _ _ => ContinuousMap.ext fun _ => rfl
      add_right := fun _ _ _ => map_add _ _ _
      smul_right := fun _ _ _ => map_smul _ _ _
      bound := ⟨1, zero_lt_one, fun B x => by
        rw [one_mul]
        exact (pathOperator B).le_of_opNorm_le (norm_pathOperator_le B) x⟩ }

@[simp] theorem coefficientMap_apply (B : C(J, E →L[ℝ] F)) (h : C(J, E)) (t : J) :
    coefficientMap B h t = B t (h t) := rfl

theorem norm_coefficientMap_le :
    ‖coefficientMap (J := J) (E := E) (F := F)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => ?_
  rw [one_mul]
  exact norm_pathOperator_le B

end Coefficient

theorem hasFDerivAt_substitute (hU : IsOpen U) (hG : ContinuousOn G U)
    {H : ℝ × E → E →L[ℝ] F} (hH : ContinuousOn H U)
    (hd : ∀ z ∈ U, HasFDerivAt (fun x => G (z.1, x)) (H z) z.2)
    (hp : p ∈ pathDomain a b U) :
    HasFDerivAt (substitute a b G) (coefficientMap (substitute a b H p)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, h⟩ := graph_tube hU hp hH hε
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  have ht (t : Icc a b) : q t ∈ ball (p t) r := by
    rw [mem_ball, dist_eq_norm] at hq ⊢
    exact ((q - p).norm_coe_le_norm t).trans_lt hq
  have hq' : q ∈ pathDomain a b U := fun t => (h t (q t) (ht t)).1
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  simp only [ContinuousMap.sub_apply, coefficientMap_apply, substitute_apply hG hq',
    substitute_apply hG hp, substitute_apply hH hp]
  exact ((convex_ball (p t) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun x => G (t, x)) (f' := fun x => H (t, x)) (φ := H (t, p t))
    (fun x hx => (hd (t, x) (h t x hx).1).hasFDerivWithinAt)
    (fun x hx => (h t x hx).2.le) (mem_ball_self hr) (ht t)).trans
      (mul_le_mul_of_nonneg_left ((q - p).norm_coe_le_norm t) hε.le)

end Curvature.Parabolic
