import Curvature.Sharp.HeatComparison.Matrix

/-!
# Comparing heat and Fourier resolutions in any one time norm

All four bounds use the same time operation. The profile, cutoff and
comparison constants are fixed before the choice of leaf.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.HeatComparison

open Frame (Leaf)
open Heat (Profiles)
open OffDiagonal (C₁ W)
open Bands (a b d)

variable {I : Type*} {K : ℝ} {r : ℕ} (p : Profiles) (C : Cutoff)
    {L : I → Leaf K} (hL : ∀ t, (L t).density) (u : ∀ t, (L t).Pivot r)

include hL in
theorem compare {P : (I → ℝ≥0∞) → Prop} {Z : (I → ℝ≥0∞) → ℝ≥0∞}
    (hZ : Preserves P Z) (hm : ∀ j, P (fun t => a (L t) p (u t) j) ∧
      P (fun t => b (L t) C (u t) j) ∧ P (fun t => d (L t) C (u t) j)) :
    (ENNReal.ofReal (cost K r p))⁻¹ * (∑' j, Z (fun t => a (L t) p (u t) j)) ≤
      (∑' j, Z (fun t => d (L t) C (u t) j)) ∧
    (∑' j, Z (fun t => d (L t) C (u t) j)) ≤
      ENNReal.ofReal (cost K r p) * ∑' j, Z (fun t => a (L t) p (u t) j) := by
  let f (j : ℕ) (t : I) := a (L t) p (u t) j
  let g (j : ℕ) (t : I) := b (L t) C (u t) j
  let h (j : ℕ) (t : I) := d (L t) C (u t) j
  have hw (k : ℕ) : (∑' j, W (C₁ K r) j k) ≤ ENNReal.ofReal (D K r) :=
    (OffDiagonal.columns p K r k).2.2
  exact combine p
    (column hZ (m := fun j k => ENNReal.ofReal (p.M j k)) (f := f) (g := g)
      p.M_column_enorm (fun j => (hm j).2.1) (fun t => OffDiagonal.heat C p (L t) (u t)))
    (column hZ (m := fun j k => ENNReal.ofReal (p.M' j k)) (f := g) (g := f)
      p.M'_column_enorm (fun j => (hm j).1) (fun t => OffDiagonal.band C p (L t) (u t)))
    (column hZ (f := h) (g := g) hw (fun j => (hm j).2.1)
      (fun t => OffDiagonal.read C (L t) r (hL t) (u t)))
    (column hZ (f := g) (g := h) hw (fun j => (hm j).2.2)
      (fun t => OffDiagonal.unread C (L t) r (hL t) (u t)))

include hL in
theorem literal :
    (ENNReal.ofReal (cost K r p))⁻¹ * (∑' j, ⨆ t, a (L t) p (u t) j) ≤
      (∑' j, ⨆ t, d (L t) C (u t) j) ∧
    (∑' j, ⨆ t, d (L t) C (u t) j) ≤
      ENNReal.ofReal (cost K r p) * ∑' j, ⨆ t, a (L t) p (u t) j :=
  compare p C hL u literal_preserves (fun _ => ⟨trivial,trivial,trivial⟩)

def fixedHeat (A : Leaf K) (x : A.Pivot r) :=
  ‖Bands.op A r (Heat.Profile.symbol p.n (-1)) x‖ₑ +
    ∑' j : ℕ, ‖Bands.op A r (Heat.Profile.symbol (Heat.Profile.band p.n) j) x‖ₑ

theorem fixedHeat_eq (A : Leaf K) (x : A.Pivot r) :
    fixedHeat p A x = ∑' j, a A p x j := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  rfl

theorem fixedFourier_eq (A : Leaf K) (x : A.Pivot r) :
    realSpatialBesov C (realL2 (Frame.ListSpace r) (A.read r x)) = ∑' j, d A C x j := by
  rw [realSpatialBesov_eq]
  simp only [realBlock_l2,d,Bands.fourier]

theorem fixed (A : Leaf K) (hA : A.density) (x : A.Pivot r) :
    (ENNReal.ofReal (cost K r p))⁻¹ * fixedHeat p A x ≤
      realSpatialBesov C (realL2 (Frame.ListSpace r) (A.read r x)) ∧
    realSpatialBesov C (realL2 (Frame.ListSpace r) (A.read r x)) ≤
      ENNReal.ofReal (cost K r p) * fixedHeat p A x := by
  rw [fixedHeat_eq,fixedFourier_eq]
  simpa only [iSup_const] using literal p C (L := fun _ : Unit => A)
    (fun _ => hA) (fun _ => x)

end Curvature.Sharp.HeatComparison
