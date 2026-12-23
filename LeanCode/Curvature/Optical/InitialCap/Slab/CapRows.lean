import Curvature.Optical.InitialCap.Evolution.Rows

/-!
# The three cap rows with a separate constant

For Definitions `st:a19-angular-heat:setting` and `st:fm115-2:assembly-input`. The metric and frame
row, the row of half norms and the row of heat blocks are bounded by one constant times the actual
size of the cap. This constant is not the comparison constant of the leaf metric. All norms depend
only on the leaf metric, so the rows pass to any larger comparison constant.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical

open Heat (Profiles)
open Heat.Plane (Comparable)

namespace Bootstrap.CapFields

/-- The norms of the cap rows do not depend on the comparison constant. -/
theorem same_norms {K K' : ℝ} {P : Comparable K} {Q : Comparable K'} (h : P.g = Q.g)
    (F : CapFields) (p : Profiles) : Root.coordinate P = Root.coordinate Q ∧
      sobolev P F = sobolev Q F ∧ besov P F p = besov Q F p := by
  rcases P with ⟨h₁,g,h₂,h₃,h₄⟩
  rcases Q with ⟨k₁,g',k₂,k₃,k₄⟩
  change g = g' at h
  subst h
  have hh {q : ℕ} (G : Bootstrap.Field q) :
      half ⟨h₁,g,h₂,h₃,h₄⟩ G = half ⟨k₁,g,k₂,k₃,k₄⟩ G :=
    same_graph (Root.leaf ⟨h₁,g,h₂,h₃,h₄⟩) (Root.leaf ⟨k₁,g,k₂,k₃,k₄⟩) rfl rfl G (1/2)
  have hb {q : ℕ} (G : Bootstrap.Field q) :
      Blocks.coordinate p (Root.leaf ⟨h₁,g,h₂,h₃,h₄⟩) G =
        Blocks.coordinate p (Root.leaf ⟨k₁,g,k₂,k₃,k₄⟩) G :=
    InitialCap.same_heat p (Root.leaf ⟨h₁,g,h₂,h₃,h₄⟩) (Root.leaf ⟨k₁,g,k₂,k₃,k₄⟩) rfl rfl G
  refine ⟨rfl,?_,?_⟩
  · simp only [sobolev,hh]
  · rw [besov,besov,hb,hb]

/-- The metric and frame row, the half norms and the heat blocks of a cap are each at most `C·a`. -/
structure Rows {K : ℝ} (P : Comparable K) (F : CapFields) (p : Profiles) (C a : ℝ) : Prop where
  coordinate : Root.coordinate P ≤ ENNReal.ofReal (C*a)
  half : sobolev P F ≤ ENNReal.ofReal (C*a)
  blocks : besov P F p ≤ ENNReal.ofReal (C*a)

theorem Rows.mono {K : ℝ} {P : Comparable K} {F : CapFields} {p : Profiles} {C C' a a' : ℝ}
    (h : Rows P F p C a) (hC : C*a ≤ C'*a') : Rows P F p C' a' :=
  ⟨h.coordinate.trans (ENNReal.ofReal_le_ofReal hC),h.half.trans (ENNReal.ofReal_le_ofReal hC),
    h.blocks.trans (ENNReal.ofReal_le_ofReal hC)⟩

/-- The rows pass to a plane with the same metric. -/
theorem Rows.same {K K' : ℝ} {P : Comparable K} {Q : Comparable K'} {F : CapFields}
    {p : Profiles} {C a : ℝ} (h : Rows P F p C a) (hg : P.g = Q.g) : Rows Q F p C a := by
  obtain ⟨h₁,h₂,h₃⟩ := same_norms hg F p
  exact ⟨h₁ ▸ h.coordinate,h₂ ▸ h.half,h₃ ▸ h.blocks⟩

/-- The rows give the cap inequalities of the sharp prefix at a larger comparison constant. -/
theorem Rows.bounds {K K' : ℝ} {P : Comparable K} {Q : Comparable K'} {F : CapFields}
    {p : Profiles} {C a η : ℝ} (h : Rows P F p C a) (hg : P.g = Q.g) (hC : C*a ≤ K'*η) :
    Bounds Q F p η :=
  let h' := (h.same hg).mono hC
  ⟨h'.coordinate,h'.half,h'.blocks⟩

/-- The sum of the three rows. -/
theorem Rows.sum {K : ℝ} {P : Comparable K} {F : CapFields} {p : Profiles} {C a : ℝ}
    (h : Rows P F p C a) (hC : 0 ≤ C*a) :
    Root.coordinate P + sobolev P F + besov P F p ≤ ENNReal.ofReal (3*C*a) := by
  refine (add_le_add (add_le_add h.coordinate h.half) h.blocks).trans_eq ?_
  rw [← ENNReal.ofReal_add hC hC,← ENNReal.ofReal_add (add_nonneg hC hC) hC]
  exact congrArg _ (by ring)

end Bootstrap.CapFields

namespace InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere)
open Bootstrap

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

/-- The physical cap estimates bound every row with the constant of the expansion, for any
comparison constant of the leaf metric. -/
theorem Expansion.cap_rows {R : Arrays} {u : Seed} {p : Profiles} {A η K : ℝ}
    (h : Expansion R u p A η) {w : Sphere} {v : ℝ} (S : Section u w v) (P : Comparable K)
    (hP : ∀ y, P.matrix y = S.gamma R.g y) : CapFields.Rows P (S.capFields R) p A η := by
  obtain ⟨Q,hQ⟩ := h.plane w v S
  have hg : Q.g = P.g := funext fun y => by
    rw [← form_matrix P,← form_matrix Q,hP,hQ]
  refine CapFields.Rows.same ?_ hg
  obtain ⟨hs,hl,-⟩ := h.norms w v S Q hQ
  have hh {q : ℕ} (G : Bootstrap.Field q) : CapFields.half Q G ≤ fieldNorm Q G := le_self_add
  have hb {q : ℕ} (G : Bootstrap.Field q) :
      Bootstrap.Blocks.coordinate p (Root.leaf Q) G = heatBlocks p (Root.leaf Q) G := rfl
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ hs
    rw [S.graph_coordinate hQ]
  · refine le_trans ?_ hl
    have h₁ : fieldNorm Q (S.bilinear (R.chi w)) + fieldNorm Q (S.bilinear (R.kP w)) +
        fieldNorm Q (S.covector (R.kappa w)) + fieldNorm Q (S.covector (R.kappaBar w)) +
        fieldNorm Q (S.covector (R.zeta w)) + fieldNorm Q (S.scalar (R.d w)) +
        fieldNorm Q (S.covector (R.dlogb w)) ≤ S.listNorm R Q :=
      le_self_add.trans_eq (b := _ + fieldNorm Q (S.scalar (R.nu w)))
        (by rw [Section.listNorm]; abel)
    have h₂ : CutTrace.size (1/2) (fun y => R.n (S.X y) * R.d w (S.X y)) ≤
        S.massNorm R Q p := by
      rw [Section.massNorm]
      simp only [add_assoc]
      exact le_add_left le_self_add
    refine le_trans ?_ (add_le_add h₁ h₂)
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (hh _) (hh _)) (hh _)) (hh _)) (hh _)) (hh _)) (hh _)) le_rfl
  · refine le_trans ?_ hl
    rw [CapFields.besov,hb,hb]
    refine le_add_left ?_
    rw [Section.massNorm]
    simp only [add_assoc]
    refine le_add_left (le_add_left (le_add_left (le_add_left ?_)))
    rw [← add_assoc]
    exact le_self_add

end InitialCap
end Curvature.Optical
