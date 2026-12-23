import Curvature.Optical.MassiveShear.Prefix.Rays

/-!
# The ordinary norms of a prefix face

For Theorem `st:fd115-2:massive`, item 2 of `st:a19-massive-shear:setting`. The sectional norms, the
energies, the norm of `D_Bχ̂` and the ray norm of `Bτ` are terms of the ordinary estimate
`st:fd115-1:ordinary` on the face. The cap norm of ζ and the supremum of the lapse gradient are
separate terms.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Buffer (BufferSlab OrdinaryLength ordinaryLength ordinaryLength_nonneg)

variable {S Λ K v : ℝ} {B : BufferSlab S Λ} {o : B.slab.Oriented} {θ : Sphere}
    (F : Face (geometry B o) v θ)

theorem abs_length {g : ℝ × Space → ℝ} (m : OrdinaryLength)
    (h : ∀ p, g p = ordinaryLength B.phase θ m p) (p : ℝ × Space) :
    |g p| ≤ ordinaryLength B.phase θ m p := by
  rw [h,abs_of_nonneg (ordinaryLength_nonneg _ _ _ _)]

theorem sectional_le (hc : (geometry B o).Coordinates) {g : ℝ × Space → ℝ} {a : ℝ≥0∞} (i : Fin 10)
    (h : ∀ p, |g p| ≤ ordinaryLength B.phase θ (Buffer.fieldList i) p)
    (ha : (bufferFace v θ).ordinarySum B ≤ a) : F.sectional g ≤ a := by
  rw [Face.sectional]
  refine iSup₂_le fun t ht => ?_
  have h₁ := leaf_le F hc h ht 2
  have h₂ := leaf_le F hc h ht 4
  have h₃ := Buffer.Face.field_le_sum (f := bufferFace v θ) (B := B) i ht
  exact (add_le_add h₁ h₂).trans (h₃.trans ha)

theorem energies_le (hc : (geometry B o).Coordinates) {a : ℝ≥0∞}
    (ha : (bufferFace v θ).ordinarySum B ≤ a) :
    F.energy (fun p => two (B.phase.jet p θ).chi) +
      F.energy (fun p => one (B.phase.jet p θ).zeta) ≤ a := by
  have h (m : OrdinaryLength) {g : ℝ × Space → ℝ} (hg : ∀ p, g p = ordinaryLength B.phase θ m p) :=
    bulk_le F hc (abs_length m hg)
  have h₀ := (Buffer.Face.bulk_le_sum (f := bufferFace v θ) (B := B)).2.1
  have h₁ : F.energy (fun p => two (B.phase.jet p θ).chi) ≤
      (bufferFace v θ).firstEnergy B .chi .nablaChi .Lchi :=
    (add_le_add (add_le_add (h .chi fun _ => rfl) (h .nablaChi fun _ => rfl))
      (h .Lchi fun _ => rfl)).trans (le_self_add.trans le_self_add)
  have h₂ : F.energy (fun p => one (B.phase.jet p θ).zeta) ≤
      (bufferFace v θ).firstEnergy B .zeta .nablaZeta .Lzeta :=
    (add_le_add (add_le_add (h .zeta fun _ => rfl) (h .nablaZeta fun _ => rfl))
      (h .Lzeta fun _ => rfl)).trans (le_self_add.trans le_self_add)
  exact (add_le_add h₁ h₂).trans (h₀.trans ha)

/-- The left side of item 2 from the ordinary estimate, the cap norm of ζ and the lapse gradient. -/
theorem ordinary_le (hB : B.Charts 2) (hK : 1 ≤ K) (hJ : ∀ y, K⁻¹ ≤ F.setting.J (0,y))
    (hm : Measurable (((bufferFace v θ).sheet B).restrict ((bufferFace v θ).ordinary B .Btau)))
    {a z n : ℝ≥0∞} (ha : (bufferFace v θ).ordinarySum B ≤ a)
    (hz : F.capHalf (fun p => one (B.phase.jet p θ).zeta) ≤ z)
    (hn : F.bulk ⊤ (fun p => B.slab.length p (B.slab.grad p B.slab.n)) ≤ n) :
    F.ordinary ≤ 7*a + a + a + ENNReal.ofReal (2*√K) * a + z + n + a := by
  have hc := coordinates B o hB
  have h₇ : (7:ℝ≥0∞)*a = a + a + a + a + a + a + a := by ring
  have h₁ := Buffer.Face.bulk_le_sum (f := bufferFace v θ) (B := B)
  have t₁ := sectional_le F hc 0 (abs_length .chi fun _ => rfl) ha
  have t₂ := sectional_le F hc 1 (abs_length .kP fun _ => rfl) ha
  have t₃ := sectional_le F hc 2 (abs_length .zeta fun _ => rfl) ha
  have t₄ := sectional_le F hc 3 (abs_length .kappa fun _ => rfl) ha
  have t₅ := sectional_le F hc 4 (abs_length .kappaBar fun _ => rfl) ha
  have t₆ := sectional_le F hc (g := fun p => (B.phase.jet p θ).d) 5 (fun _ => le_rfl) ha
  have t₇ := sectional_le F hc (g := fun p => (B.phase.jet p θ).nu) 6 (fun _ => le_rfl) ha
  have t₈ := energies_le F hc ha
  have t₉ := (bulk_le F hc (m := .BchiHat) (abs_length .BchiHat fun _ => rfl)).trans
    ((le_self_add.trans le_self_add).trans (h₁.2.2.trans ha))
  have t₁₀ : F.rayMax (fun p => diff (Time.Domain.closedInterval B.pos)
      (fun q => PhaseSlab.tau B.phase q θ) p (B.phase.B p θ)) ≤ ENNReal.ofReal (2*√K) * a :=
    (rayMax_le F hB hK hJ hm fun p _ => (Real.enorm_eq_ofReal_abs _).le).trans
      (mul_le_mul_right (h₁.1.trans ha) _)
  have t₁₁ : ⨆ t ∈ Icc 0 S, F.leaf 2 ((geometry B o).mag θ fun p =>
      one (B.phase.gradP θ (fun q => B.phase.b q θ) p)) t ≤ a :=
    iSup₂_le fun t ht => (leaf_le F hc (m := .dPb) (abs_length .dPb fun _ => rfl) ht 2).trans
      (le_self_add.trans ((Buffer.Face.field_le_sum (f := bufferFace v θ) (B := B) 7 ht).trans ha))
  rw [h₇,Face.ordinary,add_assoc (_ + _) (F.energy _) (F.energy _)]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t₁ t₂) t₃) t₄) t₅) t₆) t₇) t₈) t₉)
      t₁₀) hz) hn) t₁₁

end Curvature.Optical.MassiveShear.Prefix
