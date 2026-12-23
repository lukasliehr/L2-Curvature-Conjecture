import Curvature.Initial.CartesianBuffer
import Curvature.Optical.InitialCap.Affine

/-!
# The angular remainder of the selected buffer seed

Lemma `st:gp2-s147-buffer:seed`. The witnesses of the Cartesian derivative proposition and of the
angular lemma are fixed before the datum, and `a_seed` is the minimum of their two thresholds. At
positive size the selected seed is the cutoff phase of the angular lemma for the same graph and the
same spatial cutoff. At size zero it is the scalar product.
-/

open Set Manifold
open scoped ENNReal ContDiff Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer.SeedBound

open Angular (Space Sphere)
open Initial
open Initial.Annulus (CutoffInput Parameters)
open Initial.StripSelection (Frame)
open Initial.SelectedAngular (roundSize globalSize)
open PreparedInitial (Seed.Choices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The witnesses of the two estimates at positive size for one preparation of the cap seed. -/
structure Witness (P : Seed.Choices p) where
  /-- The witnesses of `st:initial-cont:cartesian-buffer:derivatives`, with threshold `δ`. -/
  cartesian : CartesianBuffer.Constants P.strip
  /-- The witnesses of `st:initial-bounds:selected-phase:angular`, with threshold `ε`. -/
  M : ℝ
  ε : ℝ
  one : 1 ≤ M
  small : ε ∈ Ioc (0:ℝ) P.threshold
  angular : ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ ε →
    ∀ (hs : D.d.η.toReal ≤ P.threshold) (B : Frame),
      SelectedAngular.Estimates P.strip D (P.strip.uniform D hs) B M

theorem exists_witness (P : Seed.Choices p) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (1/2)) :
    Nonempty (Witness P) := by
  obtain ⟨W⟩ := CartesianBuffer.constants P.strip
  obtain ⟨M,hM,ε,hε,-,h⟩ := SelectedAngular.angular P.strip β hβ
  exact ⟨W,M,ε,hM,hε,h⟩

/-- The scalar product has no remainder. -/
theorem zero_size : globalSize (fun _ : Space × Sphere => (0:ℝ)) = 0 := by
  have h : ∀ (x : Space) (w : Sphere),
      SelectedAngular.Pointwise (fun _ : Space × Sphere => (0:ℝ)) w x 0 := by
    intro x w
    refine SelectedRound.pointwise contMDiffAt_const ⟨by simp,fun d => ?_,fun d => ?_,?_,
      fun d => ?_⟩
    · simp [SelectedAngular.jet]
    · simp [SelectedAngular.jet]
    · simp [Dx]
    · have hz : SelectedAngular.jet (fun _ : Space × Sphere => (0:ℝ)) w d 1 = fun _ => 0 := by
        funext y
        simp [SelectedAngular.jet]
      rw [hz]
      simp
  have hh := SelectedAngular.total le_rfl h
  rwa [mul_zero,ENNReal.ofReal_zero,nonpos_iff_eq_zero] at hh

namespace Witness

variable {P : Seed.Choices p} (W : Witness P)

/-- The threshold `a_seed`. -/
def threshold : ℝ := min W.cartesian.δ W.ε

/-- The constant `C_seed`. -/
def C : ℝ := SelectedAngular.constant W.M P.spatial

theorem threshold_mem : W.threshold ∈ Ioc (0:ℝ) P.threshold :=
  ⟨lt_min W.cartesian.small.1 W.small.1,(min_le_right _ _).trans W.small.2⟩

theorem one_le_C : 1 ≤ W.C :=
  W.one.trans (SelectedAngular.constant_ge (zero_le_one.trans W.one) P.spatial)

variable (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : Frame)
    (ha : D.d.η.toReal ≤ W.threshold)
include ha

/-- The sum of the suprema of the remainder, its differential and its round Hessian. -/
theorem remainder :
    ⨆ x, roundSize (fun z : Space × Sphere => P.U D hs B z - ⟪z.1,(z.2 : Space)⟫) x ≤
      ENNReal.ofReal (W.C * D.d.η.toReal) := by
  have hg : ⨆ x, roundSize (fun z : Space × Sphere => P.U D hs B z - ⟪z.1,(z.2 : Space)⟫) x ≤
      globalSize fun z : Space × Sphere => P.U D hs B z - ⟪z.1,(z.2 : Space)⟫ :=
    le_add_of_nonneg_right zero_le
  refine hg.trans ?_
  rcases (ENNReal.toReal_nonneg : 0 ≤ D.d.η.toReal).eq_or_lt with hz | hp
  · have h : (fun z : Space × Sphere => P.U D hs B z - ⟪z.1,(z.2 : Space)⟫) = fun _ => 0 :=
      funext fun z => sub_eq_zero.mpr (InitialCap.affine_seeds P D hs B hz.symm z.1 z.2).1
    rw [h,zero_size]
    exact zero_le
  · exact (W.angular D hp (ha.trans (min_le_right _ _)) hs B).full P.spatial

/-- The remainder on one slice of angles is at most `C_seed`, since the size is at most one. -/
theorem remainder_le (x : Space) :
    roundSize (fun z : Space × Sphere => P.U D hs B z - ⟪z.1,(z.2 : Space)⟫) x ≤
      ENNReal.ofReal W.C :=
  (le_iSup (roundSize _) x).trans ((W.remainder D hs B ha).trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (zero_le_one.trans W.one_le_C) (P.strip.bounds hs).2.1)))

/-- The Cartesian derivative bounds hold below the same threshold. -/
theorem derivatives (hp : 0 < D.d.η.toReal) :
    CartesianBuffer.Result (P.graph D hs B) P.spatial (OverlapCylinder.K P.strip) D.d.η.toReal
      W.cartesian.C (W.cartesian.C' P.spatial) :=
  W.cartesian.estimates P.spatial D hp (ha.trans (min_le_left _ _)) (P.strip.uniform D hs) B

end Witness

/-- Lemma `st:gp2-s147-buffer:seed`. For all witnesses `W` of the two estimates at positive size,
with `a_seed = W.threshold` and `C_seed = W.C`, the selected seed of every cap datum of size at
most `a_seed` is smooth, affine for `|x| ≥ 3/2` and `C_seed a`-close to `x·ω` in `C²(S²)`. At size
zero the two normalized pairs are `(I,0)` and both signed seeds are `x·ω`. -/
theorem seed_remainder (P : Seed.Choices p) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (1/2)) :
    Nonempty (Witness P) ∧ ∀ W : Witness P, W.threshold ∈ Ioc (0:ℝ) P.threshold ∧ 1 ≤ W.C ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : Frame),
        D.d.η.toReal ≤ W.threshold →
        ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (P.U D hs B) ∧
        (∀ (x : Space) (w : Sphere), 3/2 ≤ ‖x‖ → P.U D hs B (x,w) = ⟪x,w.val⟫) ∧
        ⨆ x, roundSize (fun z : Space × Sphere => P.U D hs B z - ⟪z.1,(z.2 : Space)⟫) x ≤
          ENNReal.ofReal (W.C * D.d.η.toReal) ∧
        (D.d.η.toReal = 0 →
          (D.h = (fun _ => 1) ∧ D.l = (fun _ => 0) ∧ D.g = (fun _ => 1) ∧ D.k = fun _ => 0) ∧
          ∀ (x : Space) (w : Sphere),
            P.U D hs B (x,w) = ⟪x,w.val⟫ ∧ -P.U D hs B (x,-w) = ⟪x,w.val⟫) :=
  ⟨exists_witness P hβ,fun W => ⟨W.threshold_mem,W.one_le_C,fun D hs B ha =>
    ⟨P.smooth D hs B,fun _ w hx => P.exterior D hs B hx w,W.remainder D hs B ha,fun hz =>
      ⟨InitialCap.affine_pairs P D hz,InitialCap.affine_seeds P D hs B hz⟩⟩⟩⟩

end Curvature.Optical.Buffer.SeedBound
