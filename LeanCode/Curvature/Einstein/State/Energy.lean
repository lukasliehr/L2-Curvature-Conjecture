import Curvature.Einstein.State.Energy.Lift

/-!
# The energy inequality for signed families of state derivatives

For `st:fd029-1:normalized-energy` and `st:fd029-3:iteration-bounds`,
the integrated finite family estimate applies to the actual derivative
blocks. The two orientations use the same coefficient bound. In the
multi-index case `Curve.familySize_jets` identifies the result with
the exact numerical Sobolev norm, preserving the initial coefficient.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class indices)
open Reduction (E Op State)

namespace SmoothPath
open Energy

variable {ι : Type*} {K L : Region} {T σ t : ℝ} {G : Field E} {V : Field State}
    (h : SmoothPath K L T G V) (M : ℝ) (hV : ∀ τ ∈ Icc (-T) T, size 2 (V τ) ≤ M)

include h hV

theorem energy (S : Finset ι) (Z F : ι → Field State)
    (hZ : ∀ i ∈ S, Curve (Icc (-T) T) ⊤ (Z i))
    (hF : ∀ i ∈ S, L2Path (Icc (-T) T) 0 (F i))
    (he : ∀ i ∈ S, ∀ t ∈ Icc (-T) T, ∀ x,
      Reduction.A₀ (G t x) (derivWithin (fun s => Z i s x) (Icc (-T) T) t) +
        ∑ j, Reduction.A (G t x) j (spatial (Z i) j t x) = F i t x)
    (hσ : σ = -1 ∨ σ = 1) (ht : t ∈ Icc 0 T) :
    familySize S Z (σ*t) ≤ Real.sqrt (L.timeUpper / L.timeLower) * familySize S Z 0 +
      L.timeLower⁻¹ * ∫ s in (0:ℝ)..t,
        cost L M * familySize S Z (σ*s) + familySize S F (σ*s) := by
  classical
  obtain ⟨c⟩ := coefficients h hV hσ
  choose! u v f hu hv hf hd heq hn hfn using
    fun i hi => signed_classes c h.time hσ (hZ i hi) (hF i hi) (he i hi)
  have hsym (s) (hs : s ∈ Icc 0 T) (x) : IsSelfAdjoint (c.a s x) := by
    rw [c.time s hs]
    exact Reduction.A₀_symm _
  have hsym' (s) (hs : s ∈ Icc 0 T) (j x) : IsSelfAdjoint (c.b j s x) := by
    rw [c.space s hs]
    exact (IsSelfAdjoint.all σ).smul (Reduction.A_symm _ _)
  have hb (s) (hs : s ∈ Icc 0 T) (x) (w : State) :
      L.timeLower * ‖w‖ ^ 2 ≤ ⟪w,c.a s x w⟫ ∧ ⟪w,c.a s x w⟫ ≤ L.timeUpper * ‖w‖ ^ 2 := by
    rw [c.time s hs]
    exact Reduction.bounds (h.values _ (maps hσ hs) x) w
  have H := Wave.energy_family_le S (a := c.a) (a' := c.a') (b := c.b) (b' := c.b')
    (u := u) (v := v) (g := f) h.time L.timeLower_pos c.cont c.dt hsym hsym' c.dx hb c.bound
    hu hv hf hd heq ht
  have hnorm (s) (hs : s ∈ Icc 0 T) :
      Wave.familyNorm S (fun i => Wave.value (u i s)) = familySize S Z (σ*s) :=
    congrArg Real.sqrt (Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (hn i hi s hs))
  have hforce (s) (hs : s ∈ Icc 0 T) :
      Wave.familyNorm S (fun i => f i s) = familySize S F (σ*s) :=
    congrArg Real.sqrt (Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (hfn i hi s hs))
  rw [hnorm t ht,hnorm 0 (left_mem_Icc.mpr h.time.le),mul_zero] at H
  refine H.trans_eq (congrArg (_ + ·) (congrArg (_ * ·) (intervalIntegral.integral_congr ?_)))
  intro s hs
  have hm := uIcc_subset_Icc (left_mem_Icc.mpr h.time.le) ht hs
  simp only [hnorm s hm,hforce s hm]

theorem energy_single (Z F : Field State)
    (hZ : Curve (Icc (-T) T) ⊤ Z) (hF : L2Path (Icc (-T) T) 0 F)
    (he : ∀ t ∈ Icc (-T) T, ∀ x,
      Reduction.A₀ (G t x) (derivWithin (fun s => Z s x) (Icc (-T) T) t) +
        ∑ j, Reduction.A (G t x) j (spatial Z j t x) = F t x)
    (hσ : σ = -1 ∨ σ = 1) (ht : t ∈ Icc 0 T) :
    size 0 (Z (σ*t)) ≤ Real.sqrt (L.timeUpper / L.timeLower) * size 0 (Z 0) +
      L.timeLower⁻¹ * ∫ s in (0:ℝ)..t,
        cost L M * size 0 (Z (σ*s)) + (eLpNorm (F (σ*s)) 2 volume).toReal := by
  have H := h.energy M hV {()} (fun _ => Z) (fun _ => F) (fun _ _ => hZ)
    (fun _ _ => hF) (fun _ _ => he) hσ ht
  rw [hZ.familySize_single (maps hσ ht),hZ.familySize_single h.zero_mem] at H
  refine H.trans_eq (congrArg (_ + ·) (congrArg (_ * ·) (intervalIntegral.integral_congr ?_)))
  intro s hs
  have hm := uIcc_subset_Icc (left_mem_Icc.mpr h.time.le) ht hs
  dsimp only
  rw [hZ.familySize_single (maps hσ hm),familySize_single]

end SmoothPath
end Curvature.Einstein.Iteration
