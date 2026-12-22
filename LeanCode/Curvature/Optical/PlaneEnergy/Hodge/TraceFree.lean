import Curvature.Geometry.Optical.Trace
import Curvature.Optical.PlaneEnergy.Compatible
import Curvature.Optical.PlaneEnergy.Hodge.Leaf

/-!
# Symmetric trace-free tensors on a surface

For `st:fd109-2:face-hodge`. The connection preserves symmetry and zero
trace. In an orthonormal frame on a surface the alternating derivative of
such a tensor has the two components of its divergence, up to sign.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PlaneHodge

open Tensor Tensor.WeightedContractions
open DivCurl.Recovery.Current (covAlong_traces)
open Heat.Plane (Comparable)
open Sharp (X)
open Sharp.Frame (basis Regular spatial spatialGradient)
open PlaneEnergy (sectionFlat)

section Permutation

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ι] [DecidableEq ι]
    {g : BilinearField 𝓘(ℝ,E) M} {b : Basis ι ℝ E} {p : M} {r d : ℕ} {F : Field E M 0 d}

local notation "I₀" => 𝓘(ℝ,E)

local instance (p : M) : FiniteDimensional ℝ (TangentSpace I₀ p) := tangent_finite I₀ p

theorem regular_permute (e : Fin r ≃ Fin d) (hF : RegularOn b ∞ F univ) :
    RegularOn b ∞ (fun q => permute e (F q)) univ := by
  intro χ hχ i j
  rw [Subsingleton.elim i Fin.elim0]
  refine (hF χ hχ Fin.elim0 (j ∘ e.symm)).congr ?_
  intro x hx
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hx.1
  rw [inChart_apply b hχ hq,inChart_apply b hχ hq,permute_components]

/-- Reordering slots is parallel. -/
theorem covAlong_permute (hg : SmoothMetric I₀ g) (Y : TangentField E M) (e : Fin r ≃ Fin d)
    (hF : RegularOn b ∞ F univ) :
    covAlong b hg Y (fun q => permute e (F q)) p = permute e (covAlong b hg Y F p) := by
  apply (components (preferred b p) _ _).injective
  funext ⟨i,j⟩
  rw [Subsingleton.elim i Fin.elim0,permute_components]
  have h := moving_derivative hg Y isOpen_univ (mem_univ p) hF Fin.elim0 (j ∘ e.symm)
  refine (moving_derivative hg Y isOpen_univ (mem_univ p) (regular_permute e hF) Fin.elim0
    j).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b g Y isOpen_univ (mem_univ p)] with t ht
  obtain ⟨q,_,B,_,he⟩ := ht
  simp only [he,permute_components]

end Permutation

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u) (e : Basis (Fin 2) ℝ V)
    (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)
include hs he

/-- Symmetry and zero trace of the last two slots identify the alternating
part of the first two slots with the divergence. -/
theorem alternate_trace (Z : Tensor V 0 3) (hz : ∀ i j k, jet e Z i j ![k] = jet e Z i k ![j])
    (ht : ∀ i, ∑ j, jet e Z i j ![j] = 0) :
    metricNorm L (alternate Z) ^ 2 = 2 * metricNorm L (tracePair L Z) ^ 2 := by
  rw [alternate_sq L e he,trace_sq L hs e he]
  have hv (f : (Fin 1 → Fin 2) → ℝ) : ∑ I, f I = f ![0] + f ![1] := by
    rw [DivCurl.sum_tuples_succ,Fin.sum_univ_two,Fintype.sum_unique,Fintype.sum_unique]
    exact congrArg₂ (· + ·) (congrArg f (by funext a; fin_cases a; rfl))
      (congrArg f (by funext a; fin_cases a; rfl))
  have h₀ := ht 0
  have h₁ := ht 1
  have h₂ := hz 0 0 1
  have h₃ := hz 1 0 1
  simp only [Fin.sum_univ_two] at h₀ h₁
  simp only [hv,Fin.sum_univ_two]
  have a₀ : jet e Z 0 0 ![0] = -jet e Z 0 1 ![1] := by linarith only [h₀]
  have a₁ : jet e Z 1 1 ![1] = -jet e Z 1 0 ![0] := by linarith only [h₁]
  rw [a₀,a₁,h₂,h₃]
  ring

end Algebra

variable {K : ℝ} (P : Comparable K)

theorem spatial_zero {r : ℕ} (x v : X) : spatial P (fun _ => (0 : Tensor X 0 r)) x v = 0 := by
  let Y : TangentField X X := fun _ => v
  have hz : RegularOn basis ∞ (E := X) (M := X) (fun _ => (0 : Tensor X 0 r)) univ :=
    regular_univ fun I J => by simpa only [map_zero] using contDiff_const
  have h := covAlong_const_smul (p := x) P.riemannian.toSmoothMetric Y isOpen_univ (mem_univ x) hz 0
  rw [zero_smul,zero_smul] at h
  exact h

variable {A : X → Tensor X 0 2} (hA : Regular A)
include hA

/-- On one plane the exterior derivative has the size of the divergence. -/
theorem leaf_traceFree (hs : ∀ x v w, bilinear (A x) v w = bilinear (A x) w v)
    (ht : ∀ x, tracePair (sectionFlat P x) (A x) = 0) (x : X) :
    metricNorm (sectionFlat P x) (alternate (spatialGradient P A x)) ^ 2 =
      2 * metricNorm (sectionFlat P x)
        (tracePair (sectionFlat P x) (spatialGradient P A x)) ^ 2 := by
  classical
  let e := Initial.TensorLeaf.e P x
  have hf := regular_univ hA
  have hp (y : X) : permute (Equiv.swap (0 : Fin 2) 1) (A y) = A y := by
    apply (covariantEquiv X 2).injective
    ext v
    rw [permute_apply,covariant_apply,covariant_apply]
    refine (value_two (A y) _).trans ((hs y _ _).trans ?_)
    exact (value_two (A y) v).symm
  have hc (v : X) : permute (Equiv.swap (0 : Fin 2) 1) (spatial P A x v) = spatial P A x v := by
    let Y : TangentField X X := Function.update (0 : TangentField X X) x v
    have h : spatial P (fun q => permute (Equiv.swap (0 : Fin 2) 1) (A q)) x v =
        permute (Equiv.swap (0 : Fin 2) 1) (spatial P A x v) := by
      have h := covAlong_permute (p := x) P.riemannian.toSmoothMetric Y
        (Equiv.swap (0 : Fin 2) 1) hf
      simp only [covAlong,show Y x = v from Function.update_self ..] at h
      exact h
    rw [funext hp] at h
    exact h.symm
  have hd (v : X) : tracePair (sectionFlat P x) (spatial P A x v) = 0 := by
    let Y : TangentField X X := Function.update (0 : TangentField X X) x v
    have h : spatial P (fun q => tracePair (sectionFlat P q) (A q)) x v =
        tracePair (sectionFlat P x) (spatial P A x v) := by
      have h := covAlong_traces (r := 0) (m := 1) P.riemannian.toSmoothMetric Y isOpen_univ
        (mem_univ x) hf
      simp only [covAlong,show Y x = v from Function.update_self ..] at h
      exact h
    rw [funext ht] at h
    exact h.symm.trans (spatial_zero P x v)
  have hj (i j k : Fin 2) : jet e (spatialGradient P A x) i j ![k] =
      components e 0 2 (spatial P A x (e i)) (Fin.elim0,![j,k]) := by
    rw [← Sharp.Frame.spatial_insert]
    refine (insert_basis e (spatialGradient P A x) i Fin.elim0 (Fin.cons j ![k])).symm.trans ?_
    rfl
  refine alternate_trace (sectionFlat P x) (P.symm x) e (Initial.TensorLeaf.ortho P x) _
    (fun i j k => ?_) fun i => ?_
  · rw [hj,hj]
    conv_lhs => rw [← hc,permute_components]
    refine congrArg (fun J => components e 0 2 (spatial P A x (e i)) (Fin.elim0,J)) ?_
    funext a
    fin_cases a <;> rfl
  · have h := congrArg (fun T => components e 0 0 T (Fin.elim0,Fin.elim0)) (hd (e i))
    simp only [map_zero,Pi.zero_apply] at h
    rw [trace_component (n := 0) (sectionFlat P x) (P.symm x) e
      (Initial.TensorLeaf.ortho P x)] at h
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h
    rw [hj]
    refine congrArg (fun J => components e 0 2 (spatial P A x (e i)) (Fin.elim0,J)) ?_
    funext a
    fin_cases a <;> rfl

end Curvature.Optical.PlaneHodge
