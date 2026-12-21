import Curvature.Registration.Prefix.Physical.Basic

/-!
# Scaled physical leaf and label sizes

For `st:fd195-1:physical`, form the scaled curvature tensors in the
original spacetime and evaluate with the scaled observer. The initial
inclusion uses the prescribed labels. The derivative convention in
the intrinsic size is the one of the initial datum.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.PhysicalPrefix
open Harmonic (X volumeMeasure)
open Temporal (Leaf ambient)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {K v₀ T₀ η r : ℝ} {m : ℕ} (P : PhysicalPrefix K v₀ T₀ η r m)
attribute [local instance] Temporal.Space.leaf_countable

abbrev start : P.W.J := ⟨0,P.W.J.zero⟩
abbrev ι := ambient P.W.F 0
theorem initial_eq : P.ι = P.W.ι := funext P.W.dev.initial

theorem initial_inclusion :
    Hypersurface.Spacelike (E := X) P.W.g P.ι
      (fun x => normal P.W.I P.W.g P.W.t (P.ι x)) P.W.dev.space.slab.orientation :=
  P.W.dev.product.spacelike P.W.dev.space P.start

theorem scaled_initial :
    DivCurl.MaximalVacuum (E := X) ((r^2)⁻¹ • P.W.g) P.ι
      (r • fun x => normal P.W.I P.W.g P.W.t (P.ι x))
      (P.W.dev.space.slab.orientation.rescale P.scale_pos) := by
  let L := P.initial_inclusion
  let H := L.rescale P.scale_pos
  have hv : H.ambient.Vacuum := by
    have hr := P.scale_pos
    have h : H.ambient.ricciJet 0 = L.ambient.ricciJet 0 :=
      (L.ambient.connection_scaling (by positivity : 0 < (r^2)⁻¹)).2.2.2.2
    exact fun p => (congrFun h p).trans (P.W.dev.vacuum p)
  refine ⟨H.spatial_dim,H.ambient_dim,H.atlas,H.ambient,hv,H.embedding,H.smooth,
    H.positive,H.normal_smooth,H.unit,H.normal,H.future,?_⟩
  intro p b hb
  have ht : Initial.trace H.spatial H.k p = 0 := by
    rw [L.second_scale P.scale_pos]
    exact (MaximalSlab.trace_scale L.spatial P.scale_pos H.spatial L.k p).trans
      (mul_eq_zero_of_right _ (P.W.dev.mean_zero P.start p))
  rw [Initial.trace_components _ _ b,Initial.inverseGram] at ht
  have he : (Matrix.of fun i j => H.spatial.flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [he,Matrix.inv_eq_left_inv (Matrix.one_mul _)] at ht
  simpa only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] using! ht

theorem scaled_forms :
    inducedField S P.W.I P.ι ((r^2)⁻¹ • P.W.g) = (r^2)⁻¹ • P.W.D.g ∧
    P.scaled_initial.k = r⁻¹ • P.W.D.k :=
  ⟨(P.initial_inclusion.induced_scale P.scale_pos).trans
      (congrArg ((r^2)⁻¹ • ·) P.W.dev.initial_metric),
    (P.initial_inclusion.second_scale P.scale_pos).trans
      (congrArg (r⁻¹ • ·) P.W.dev.initial_second)⟩

abbrev leaf (s : P.W.J) := P.W.scaledLeaf s P.scale_pos

def hₑ (p : ℕ) (s : P.W.J) :=
  ∑ i ∈ Finset.range (p+1), eLpNorm ((P.leaf s).WLength i) 2 (volumeMeasure (P.leaf s).spatial)

def Qₑ (p : ℕ) := P.scaled_initial.spatial.intrinsicSize
  (P.scaled_initial.k_smooth Initial.basis).coarea p

def H (p : ℕ) (s : P.W.J) := (P.W.dev.H s p).toReal
def Q (p : ℕ) := (P.Qₑ p).toReal
def h (p : ℕ) (s : P.W.J) := (P.hₑ p s).toReal
def sup (p : ℕ) := ⨆ s : P.W.J, P.hₑ p s

theorem scaled_WSize (s : P.W.J) (i : ℕ) :
    (P.leaf s).WSize b₀ i 2 =
      eLpNorm ((P.leaf s).WLength i) 2 (volumeMeasure (P.leaf s).spatial) := by
  rw [DivCurl.MaximalVacuum.WSize,IsRiemannian.scalarLp_univ]
  exact eLpNorm_completion_eq (μ := volumeMeasure (P.leaf s).spatial)
    ((P.leaf s).continuous_WLength i).aestronglyMeasurable 2

theorem observer_scale (s : P.W.J) (i : ℕ) :
    eLpNorm ((P.leaf s).WLength i) 2 (volumeMeasure (P.leaf s).spatial) =
      ENNReal.ofReal (r ^ ((i:ℝ)+1/2)) * P.W.dev.space.observerSize s i := by
  have H := (Scaling.curvature_norms (P.W.dev.space.spacelike s) b₀ P.scale_pos i univ).1
  rw [Measure.restrict_univ,Measure.restrict_univ,IsLorentzian.observerL2_eq_eLpNorm,
    IsLorentzian.observerL2_eq_eLpNorm] at H
  exact H

theorem hₑ_eq (p : ℕ) (s : P.W.J) :
    P.hₑ p s = ∑ i ∈ Finset.range (p+1), ENNReal.ofReal (r ^ ((i:ℝ)+1/2)) *
      P.W.dev.space.observerSize s i :=
  Finset.sum_congr rfl fun i _ => P.observer_scale s i

theorem Qₑ_eq (p : ℕ) :
    P.Qₑ p = ∑ i ∈ Finset.range (p+1), ENNReal.ofReal (r ^ ((i:ℝ)+1/2)) *
      P.W.D.metric.intrinsicTerm P.W.D.k_regular.coarea i := by
  let L := P.initial_inclusion
  let h := L.k_regular Initial.basis
  have he : inducedField S S (Diffeomorph.refl S P.W.D.M ∞) P.W.D.g =
      inducedField S P.W.I P.ι P.W.g := by
    refine Eq.trans ?_ P.W.dev.initial_metric.symm
    funext x
    ext u v
    change inducedField S S id _ x u v = _
    rw [inducedField_apply,mfderiv_id]
    rfl
  have hk : inducedField S S (Diffeomorph.refl S P.W.D.M ∞) P.W.D.k = L.k := by
    refine Eq.trans ?_ P.W.dev.initial_second.symm
    funext x
    ext u v
    change inducedField S S id _ x u v = _
    rw [inducedField_apply,mfderiv_id]
    rfl
  unfold Qₑ IsRiemannian.intrinsicSize
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := IsometricPullback.intrinsicTerm (Diffeomorph.refl S P.W.D.M ∞)
    L.spatial P.W.D.metric he h P.W.D.k_regular.coarea hk i
  exact (L.spatial.intrinsicTerm_scale h P.scale_pos P.scaled_initial.spatial
    (P.scaled_initial.k_smooth Initial.basis).coarea (L.second_tensor_scale P.scale_pos) i).trans
      (congrArg (_ * ·) hi)

end Curvature.Registration.PhysicalPrefix
