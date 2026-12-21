import Curvature.Geometry.Optical.Phase
import Curvature.Hypersurface.Second

/-!
# Restricting the optical fields to a slice

For st:geometry:optical-def, identify the slice Levi-Civita derivative
by the hypersurface splitting. This gives joint smoothness of the
screen form θ from its ambient representative.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

theorem embedded (a : Data (E := E) I M) (t : I) :
    Hypersurface.Embedded (E := E) a.metric (fun x => (t,x)) (fun x => a.T (t,x)) (-1) := by
  refine ⟨a.smooth, leaf_smoothEmbedding t, by rw [finrank_prod, finrank_self, add_comm],
    by norm_num, ?_, ?_, fun _ => a.unit _, a.orthogonal t⟩
  · rw [a.leaf_metric]
    exact (a.riemannian t t.property).positive
  · intro C
    have H := vectorCoords_regularOn C.hψ (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))
      isOpen_univ a.T_smooth.contMDiffOn
    rw [preimage_univ, inter_univ] at H
    refine (H.comp C.L.contDiff.contDiffOn C.maps_target).congr ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := C.χ.surjOn hz
    rw [C.coords_apply hx, Function.comp_apply, ← C.coord x hx, vectorCoords_apply C.hψ (C.maps hx)]

def leafN (t : I) : TangentField E M :=
  (fun x => -f.b (t,x)) • gradient S (a.h t) (fun x => f.u (t,x))

theorem leafN_eq (hp : p ∈ U) : f.N p = (0, f.leafN p.1 p.2) := by
  change (-f.b p) • f.spatialGradient p = _
  rw [f.spatialGradient_leaf hp]
  exact Prod.ext (smul_zero _) rfl

theorem smooth_leafN (t : I) :
    SmoothOn (f.leafN t) ((fun x => (t,x)) ⁻¹' U) := by
  have ho : IsOpen ((fun x => (t,x)) ⁻¹' U) :=
    f.isOpen.preimage (leaf_smooth (E := E) (M := M) t).continuous
  have hb := f.smooth_b.comp (leaf_smooth (E := E) (M := M) t).contMDiffOn (mapsTo_preimage _ _)
  have hu := f.smooth.comp (leaf_smooth (E := E) (M := M) t).contMDiffOn (mapsTo_preimage _ _)
  exact hb.neg.smul_section (smooth_gradient (a.riemannian t t.property).toSmoothMetric ho hu)

private theorem same_connection {h h' : BilinearField S M} (hh : SmoothMetric S h)
    (hh' : SmoothMetric S h') (he : h = h') (Y : TangentField E M) (x : M) :
    hh.vectorDerivative Y x = hh'.vectorDerivative Y x := by
  subst h'
  rfl

theorem derivative_leaf (hp : p ∈ U) (x y : TangentSpace S p.2) :
    a.metric p (a.smooth.vectorDerivative f.N p (0,x)) (0,y) =
      a.h p.1 p.2 ((a.riemannian p.1 p.1.property).toSmoothMetric.vectorDerivative
        (f.leafN p.1) p.2 x) y := by
  obtain ⟨t,z⟩ := p
  let j := fun y : M => (t,y)
  let H := embedded a t
  have ho : IsOpen (j ⁻¹' U) := f.isOpen.preimage (leaf_smooth (E := E) (M := M) t).continuous
  have hv := (f.smooth_leafN t).contMDiffAt (ho.mem_nhds (show z ∈ j ⁻¹' U from hp))
  have hd := H.tangent_derivative (Y := f.leafN t) hv x
  have he : ∀ᶠ w in 𝓝 z, Hypersurface.Embedded.lifted j (f.leafN t) w = f.N (j w) := by
    filter_upwards [ho.mem_nhds (show z ∈ j ⁻¹' U from hp)] with w hw
    rw [f.leafN_eq hw]
    exact leaf_deriv _ _ _
  have hD := Hypersurface.derivativeAlong_extension (Y := Hypersurface.Embedded.lifted j (f.leafN t))
    (Z := f.N) H.ambient ((leaf_smooth (E := E) (M := M) t).mdifferentiable (by simp) z)
    ((f.smooth_N.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)) he x
  have hc := same_connection H.induced.toSmoothMetric
    (a.riemannian t t.property).toSmoothMetric (a.leaf_metric t) (f.leafN t) z
  rw [hD, hc, leaf_deriv, leaf_deriv] at hd
  have hz := a.orthogonal t z y
  rw [leaf_deriv] at hz
  dsimp only [j] at hd
  erw [hd, map_sub, sub_apply, map_smul, smul_apply, hz, smul_zero, sub_zero, a.metric_apply]
  simp only [mul_zero, zero_add]

def kappa (p : I × M) : TangentSpace S p.2 →L[ℝ] ℝ :=
  a.second p.1 p.2 (f.N p : ℝ × E).2

def d (p : I × M) : ℝ :=
  f.kappa p (f.N p : ℝ × E).2 - act f.N (Real.log ∘ a.lapseValue) p

theorem kappa_apply (p : I × M) (x : TangentSpace S p.2) :
    f.kappa p x = -a.metric p (a.smooth.cov f.N a.T p) (0,x) := by
  have he : ((0:ℝ),(f.N p : ℝ × E).2) = (f.N p : ℝ × E) :=
    Prod.ext (f.horizontal_N p).symm rfl
  rw [kappa, a.second_apply, he]
  rfl

theorem smooth_d : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.d U := by
  have hn : ContMDiff A 𝓘(ℝ,ℝ) ∞ (Real.log ∘ a.lapseValue) :=
    fun p => (Real.contDiffAt_log.mpr (a.lapse_pos p).ne').comp_contMDiffAt (a.lapse_smooth p)
  have h₁ := smooth_pair a.smooth f.isOpen
    (a.smooth.cov_smooth f.isOpen f.smooth_N a.T_smooth.contMDiffOn) f.smooth_N
  refine (h₁.neg.sub (smooth_action a.smooth f.isOpen f.smooth_N hn.contMDiffOn)).congr ?_
  intro x _
  have he : ((0:ℝ),(f.N x : ℝ × E).2) = (f.N x : ℝ × E) :=
    Prod.ext (f.horizontal_N x).symm rfl
  rw [d, f.kappa_apply, he]

end Curvature.Optical.Phase
