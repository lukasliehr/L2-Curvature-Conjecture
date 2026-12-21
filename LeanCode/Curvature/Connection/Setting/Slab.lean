import Curvature.Connection.Setting.Level
import Curvature.Geometry.MaximalSlab.Geometry

/-!
# Maximal slabs as connection settings

Definition 37.1 (`st:connection:setting`). Retain the supplied level charts,
future cone and frame, including at the first and last times.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.MaximalSlab
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

include h in
theorem connection_level (s : J) : Connection.Level A S t s.val (inclusion J t s) := by
  refine ⟨chartExtensions_of_smooth contMDiff_id, Topology.IsEmbedding.subtypeVal,
    (h.level s).smooth, chartExtensions_of_smooth (h.level s).smooth, h.immersion s, ?_⟩
  ext p
  exact ⟨by rintro ⟨x, rfl⟩; exact x.property, fun hp => ⟨⟨p,hp⟩,rfl⟩⟩

include h in
theorem connection_levels : Connection.HasLevels A t := by
  intro u hu
  let s : J := ⟨u, h.onto ▸ hu⟩
  exact ⟨X, inferInstance, S, inferInstanceAs (ChartedSpace X (Leaf J t s)),
    inferInstanceAs (IsManifold S ∞ (Leaf J t s)), h.connection_level s⟩

variable (frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace A p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0)
    (first : ∀ p, frame p 0 = normal A g t p)
    (smooth : ∀ i, SmoothField A (fun p => frame p i))

include orthonormal first in
theorem adapted_maximal (p : M) :
    ∑ i : Fin 3, h.metric.secondForm t p (frame p i.succ) (frame p i.succ) = 0 := by
  let s : J := ⟨t p,h.values p⟩
  let x : Leaf J t s := ⟨p,rfl⟩
  let j := inclusion J t s
  let v (i : Fin 3) := Connection.Level.project S j g x (frame p i.succ)
  have he (i : Fin 3) : mfderiv S A j x (v i) = frame p i.succ := by
    apply Connection.Level.project_tangent (h.level s).spatial.toSmoothMetric
    change frame p i.succ ∈ LinearMap.range (mfderiv S A (inclusion J t s) x).toLinearMap
    rw [h.tangent s]
    change mvfderiv A t p (frame p i.succ) = 0
    have H : g p (frame p 0) (frame p i.succ) = 0 :=
      (orthonormal p 0 i.succ).trans (if_neg (Ne.symm (Fin.succ_ne_zero i)))
    rw [first, normal, map_smul, smul_apply, smul_eq_mul, h.metric.gradient_pairing] at H
    exact (mul_eq_zero.mp H).resolve_left (neg_ne_zero.mpr (lapse_pos (h.timelike p)).ne')
  have ho (i k) : inducedField S A j g x (v i) (v k) = if i = k then 1 else 0 := by
    rw [inducedField_apply, he, he]
    simpa only [ContinuousLinearMap.toBilinForm_apply, Fin.succ_ne_zero, if_false,
      Fin.succ_inj] using! orthonormal p i.succ k.succ
  obtain ⟨b,hb⟩ := Connection.Level.ortho_basis v ho
  have H := (h.maximal_vacuum s).maximal x b (by intro i k; rw [hb]; exact ho i k)
  rw [hb] at H
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) H
  have H' := h.metric.level_secondForm h.clock h.timelike
    ((h.connection_level s).smooth.mdifferentiable (by simp) x) (v i) (v i)
  exact (show h.metric.secondForm t p (frame p i.succ) (frame p i.succ) =
      h.metric.secondForm t p (mfderiv S A j x (v i)) (mfderiv S A j x (v i)) by
        rw [he]).trans H'.symm

/-- Add just the smooth adapted frame to a maximal slab. -/
def toSetting : Setting A g t where
  dim := by simp
  atlas := h.atlas
  metric := h.metric
  orientation := o
  clock := h.clock
  timelike := h.timelike
  past := h.past
  levels := h.connection_levels
  frame := frame
  orthonormal := orthonormal
  first := first
  smooth := smooth
  maximal := h.adapted_maximal frame orthonormal first

end Curvature.MaximalSlab
