import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds
import Curvature.Strategy.Provisional.RowContinuity

/-!
# Improvement of the second row

For `st:fd152-4:bootstrap`. Every point of a face lies on one ray. If the ray sum of the face is at
most `B` and `b ≤ 2`, the increments of `τ` and `b` from time zero are at most `B²` and `2B`. With
the cap values and the energies of `χ` and `ζ` this bounds the second row on the whole prefix.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (tau)

variable {S Λ : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {c B C₀ : ℝ}

/-- The norms of `χ` and `d` on one ray are summands of the first row. -/
theorem ray_pair_le {γ : ℝ → Space} (hγ : IsRay T σ θ c γ) (r : ℝ) :
    eLpNorm (fun s => fieldLength T σ θ (chiField T σ θ) (s,γ s)) 2 (volume.restrict (Icc 0 r)) +
      eLpNorm (fun s => fieldLength T σ θ (defectField T σ θ) (s,γ s)) 2
        (volume.restrict (Icc 0 r)) ≤ rayRow T σ θ c r := by
  have h {k : ℕ} (F : SlotField k) : eLpNorm (fun s => fieldLength T σ θ F (s,γ s)) 2
      (volume.restrict (Icc 0 r)) ≤ rayNorm T σ θ c r F :=
    le_iSup₂_of_le (f := fun (γ : ℝ → Space) (_ : IsRay T σ θ c γ) =>
      eLpNorm (fun t => (T.phase σ).size (t,γ t) θ (F (t,γ t))) 2 (volume.restrict (Icc 0 r)))
      γ hγ le_rfl
  exact (add_le_add (h _) (h _)).trans (le_self_add.trans le_self_add)

/-- The suprema of `|τ|` and `|b-1|` over the face, from the ray sum and the cap values. -/
theorem trace_suprema (h : UniformDatum T Λ) (hB : 0 ≤ B)
    (hray : rayRow T σ θ c S ≤ ENNReal.ofReal B)
    (hb : ∀ t ∈ Icc 0 S, ∀ x : Space, T.b σ (t,x) θ ≤ 2)
    (hcap : ∀ x : Space, |tau (T.phase σ) (0,x) θ| ≤ C₀ ∧ |T.b σ (0,x) θ - 1| ≤ C₀) :
    pointSup T σ θ c S (fun p => tau (T.phase σ) p θ) ≤ ENNReal.ofReal (C₀ + B^2) ∧
      pointSup T σ θ c S (fun p => T.b σ p θ - 1) ≤ ENNReal.ofReal (C₀ + 2*B) := by
  have key (p : Event) (hp : p ∈ faceSet T σ θ c S) :
      |tau (T.phase σ) p θ| ≤ C₀ + B^2 ∧ |T.b σ p θ - 1| ≤ C₀ + 2*B := by
    obtain ⟨t,x⟩ := p
    have ht : t ∈ Icc 0 S := hp.1
    obtain ⟨γ,hγ,hx,-⟩ := h.exists_ray (σ := σ) (θ := θ) ht (x := x) hp.2
    obtain ⟨h₁,h₂⟩ := RowContinuity.ray_increments h hγ le_rfl (fun s hs => hb s hs _) ht
    have h₃ := (ray_pair_le hγ S).trans hray
    have h₄ : ENNReal.ofReal |tau (T.phase σ) (t,γ t) θ - tau (T.phase σ) (0,γ 0) θ| ≤
        ENNReal.ofReal (B^2) := by
      rw [ENNReal.ofReal_pow hB]
      exact h₁.trans (pow_le_pow_left' h₃ 2)
    have h₅ : ENNReal.ofReal |T.b σ (t,γ t) θ - T.b σ (0,γ 0) θ| ≤ ENNReal.ofReal (2*B) := by
      rw [ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_ofNat]
      exact h₂.trans (mul_le_mul_right (le_add_self.trans h₃) 2)
    replace h₄ := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp h₄
    replace h₅ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h₅
    obtain ⟨c₁,c₂⟩ := hcap (γ 0)
    rw [hx] at h₄ h₅
    have a₁ := abs_sub_abs_le_abs_sub (tau (T.phase σ) (t,x) θ) (tau (T.phase σ) (0,γ 0) θ)
    have a₂ := abs_sub_abs_le_abs_sub (T.b σ (t,x) θ - 1) (T.b σ (0,γ 0) θ - 1)
    rw [sub_sub_sub_cancel_right] at a₂
    exact ⟨by linarith,by linarith⟩
  exact ⟨iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal (key p hp).1,
    iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal (key p hp).2⟩

/-- The second row of a face, from the energies, the ray sum and the cap values. -/
theorem supremumRow_le {A : ℝ} (h : UniformDatum T Λ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (he : sevenEnergies T σ θ c S ≤ ENNReal.ofReal A)
    (hray : rayRow T σ θ c S ≤ ENNReal.ofReal B)
    (hb : ∀ t ∈ Icc 0 S, ∀ x : Space, T.b σ (t,x) θ ≤ 2)
    (hcap : ∀ x : Space, |tau (T.phase σ) (0,x) θ| ≤ C₀ ∧ |T.b σ (0,x) θ - 1| ≤ C₀) :
    supremumRow T σ θ c S ≤ ENNReal.ofReal (A + (C₀ + B^2) + (C₀ + 2*B)) := by
  obtain ⟨h₁,h₂⟩ := trace_suprema h hB hray hb hcap
  have h₃ : faceEnergy T σ θ c S (chiField T σ θ) + faceEnergy T σ θ c S (zetaField T σ θ) ≤
      sevenEnergies T σ θ c S :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add hA (by positivity)]
  exact add_le_add (add_le_add (h₃.trans he) h₁) h₂

end Curvature.Strategy.Provisional
