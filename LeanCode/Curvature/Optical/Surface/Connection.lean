import Curvature.Geometry.GeometricCurvature
import Curvature.Geometry.Optical.Smooth

/-!
# Connection and curvature in an oriented surface frame

Intrinsic part of `st:x3-098:surface-connection`. The two frame vectors
need only be smooth on the given open set. The test vector fields may
be smooth on an even smaller open set, as is needed in arbitrary charts.
-/

open Filter Module Set IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Surface

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)

structure Frame (g : BilinearField I M) (U : Set M) where
  metric : IsRiemannian I g
  dimension : finrank ℝ E = 2
  isOpen : IsOpen U
  e : Fin 2 → TangentField E M
  smooth : ∀ i, SmoothOn (e i) U
  ortho : ∀ p ∈ U, ∀ i j, g p (e i p) (e j p) = if i = j then 1 else 0

namespace Frame

variable {g : BilinearField 𝓘(ℝ,E) M} {U W : Set M} (f : Frame g U)
    {p : M} {X Y : TangentField E M}

/-- The connection form evaluated on a vector field. -/
def Γ (X : TangentField E M) (p : M) : ℝ :=
  g p (f.metric.cov X (f.e 0) p) (f.e 1 p)

/-- The exterior derivative, with the bracket term retained. -/
def dΓ (X Y : TangentField E M) (p : M) : ℝ :=
  act X (f.Γ Y) p - act Y (f.Γ X) p - f.Γ (mlieBracket I X Y) p

/-- The area form oriented by the ordered frame. -/
def area (p : M) (u v : TangentSpace I p) : ℝ :=
  g p u (f.e 0 p) * g p v (f.e 1 p) - g p u (f.e 1 p) * g p v (f.e 0 p)

theorem area_frame (hp : p ∈ U) : f.area p (f.e 0 p) (f.e 1 p) = 1 := by
  simp [area,f.ortho _ hp]

/-- Gaussian curvature with the acted-on vector in the last slot. -/
def K (p : M) : ℝ :=
  f.metric.four p (f.e 0 p) (f.e 1 p) (f.e 0 p) (f.e 1 p)

theorem Γ_smooth (ho : IsOpen W) (hw : W ⊆ U) (hX : SmoothOn X W) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (f.Γ X) W :=
  smooth_pair f.metric.toSmoothMetric ho (f.metric.cov_smooth ho hX ((f.smooth 0).mono hw))
    ((f.smooth 1).mono hw)

theorem basis_at (hp : p ∈ U) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace I p), Observer.OrthoFrame (g p).toBilinForm b ∧
      ∀ i, b i = f.e i p := by
  letI := tangent_finite I p
  let v (i : Fin 2) := f.e i p
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h := congrArg (g p (v i)) hc
    simpa only [v,map_sum,map_smul,f.ortho _ hp,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq,map_zero] using h
  have hn : Fintype.card (Fin 2) = finrank ℝ (TangentSpace I p) := by
    rw [tangent_finrank («I» := I),f.dimension,Fintype.card_fin]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hi hn,?_,?_⟩
  · intro i j
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    exact f.ortho p hp i j
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem expand (hp : p ∈ U) (v : TangentSpace I p) :
    v = g p v (f.e 0 p) • f.e 0 p + g p v (f.e 1 p) • f.e 1 p := by
  obtain ⟨b,hb,he⟩ := f.basis_at hp
  have h := b.sum_repr v
  rw [Fin.sum_univ_two,← hb.coord,← hb.coord,he,he] at h
  exact h.symm

theorem skew (hp : p ∈ U) (X : TangentField E M) (i j : Fin 2) :
    g p (f.metric.cov X (f.e i) p) (f.e j p) =
      -g p (f.metric.cov X (f.e j) p) (f.e i p) := by
  have he : (fun q => g q (f.e i q) (f.e j q)) =ᶠ[𝓝 p] fun _ => if i = j then (1:ℝ) else 0 :=
    (f.isOpen.eventually_mem hp).mono fun q hq => f.ortho q hq i j
  have hd (i) := ((f.smooth i).contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt
    (by simp)
  have ht := f.metric.cov_compatible X (hd i) (hd j)
  rw [f.metric.symm p (f.e i p)] at ht
  apply eq_neg_of_add_eq_zero_left
  refine ht.symm.trans ?_
  change mfderiv I 𝓘(ℝ,ℝ) _ p (X p) = 0
  rw [he.mfderiv_eq,mfderiv_const]
  rfl

theorem diagonal (hp : p ∈ U) (X : TangentField E M) (i : Fin 2) :
    g p (f.metric.cov X (f.e i) p) (f.e i p) = 0 := by
  linarith only [f.skew hp X i i]

theorem cov_first (hp : p ∈ U) (X : TangentField E M) :
    f.metric.cov X (f.e 0) p = f.Γ X p • f.e 1 p := by
  rw [f.expand hp (f.metric.cov X (f.e 0) p), f.diagonal hp, zero_smul, zero_add]
  rfl

theorem cov_second (hp : p ∈ U) (X : TangentField E M) :
    f.metric.cov X (f.e 1) p = (-f.Γ X p) • f.e 0 p := by
  rw [f.expand hp (f.metric.cov X (f.e 1) p), f.diagonal hp, zero_smul, add_zero, f.skew hp]
  rfl

private theorem act_Γ (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (X : TangentField E M) (hY : SmoothOn Y W) :
    act X (f.Γ Y) p =
      g p (f.metric.cov X (f.metric.cov Y (f.e 0)) p) (f.e 1 p) := by
  have hd := ((f.metric.cov_smooth ho hY ((f.smooth 0).mono hw)).contMDiffAt
    (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have he := ((f.smooth 1).contMDiffAt (f.isOpen.mem_nhds (hw hp))).mdifferentiableAt (by simp)
  unfold Γ
  rw [f.metric.cov_compatible X hd he]
  suffices g p (f.metric.cov Y (f.e 0) p) (f.metric.cov X (f.e 1) p) = 0 by rw [this,add_zero]
  rw [f.cov_second (hw hp),map_smul,f.diagonal (hw hp),smul_zero]

theorem dΓ_eq_four (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hY : SmoothOn Y W) :
    f.dΓ X Y p = -f.metric.four p (X p) (Y p) (f.e 0 p) (f.e 1 p) := by
  rw [dΓ,f.act_Γ ho hw hp X hY,f.act_Γ ho hw hp Y hX,f.metric.four_swap_last,
    neg_neg,f.metric.lower_mixed,f.metric.mixed_eq_commutator ho hX hY
      ((f.smooth 0).mono hw) hp]
  simp only [map_sub,sub_apply,Γ]

private theorem expand_four (hp : p ∈ U) (u v z w : TangentSpace I p) :
    f.metric.four p u v z w = f.area p u v * f.metric.four p (f.e 0 p) (f.e 1 p) z w := by
  have hd (i) : f.metric.four p (f.e i p) (f.e i p) z w = 0 := by
    linarith only [f.metric.four_swap_first (p := p) (f.e i p) (f.e i p) z w]
  have hx : ∀ u v : TangentSpace I p,
      f.metric.four p u v z w = g p u (f.e 0 p) * f.metric.four p (f.e 0 p) v z w +
        g p u (f.e 1 p) * f.metric.four p (f.e 1 p) v z w := by
    intro x y
    conv_lhs => rw [f.expand hp x]
    simp only [SmoothMetric.lower_mixed,SmoothMetric.mixed,map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul]
  rw [hx u v, f.metric.four_swap_first (f.e 0 p) v, f.metric.four_swap_first (f.e 1 p) v,
    hx v (f.e 0 p),hx v (f.e 1 p),hd,hd,
    f.metric.four_swap_first (f.e 1 p) (f.e 0 p),area]
  ring

/-- The surface connection identity, with arbitrary local test fields. -/
theorem curvature (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hY : SmoothOn Y W) :
    f.dΓ X Y p = -f.K p * f.area p (X p) (Y p) := by
  rw [f.dΓ_eq_four ho hw hp hX hY,f.expand_four (hw hp),K]
  ring

end Frame
end Curvature.Optical.Surface
