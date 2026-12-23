import Curvature.Optical.MassiveShear.FaceEnergy
import Curvature.Optical.MassiveShear.ShearRow
import Curvature.Optical.MassiveShear.SliceGradient

/-!
# The incoming derivative of the shear on a face

This proves `st:fd116-2:incoming`. In the parallel frame the incoming derivative is the trace-free
part of `2d_Pζ` and of products. The energy of `ζ` and its half-order cap norm give the first term
in `H^{-1/2}` on every section, and the fourth powers of the coefficients give the products.
-/

open MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Angular (Sphere Space ChartPlane)
open CutTrace (LeafBound Weak listSize product_negative)
open Function (update)
open Heat.Parameter (Time)
open Massive (atTime)
open PhaseSlab (chiHat tau)
open Sharp (X)
open Sharp.Frame (ListSpace Word)

/-- The summands of a sum of nonnegative terms, for the left side of the bounds on a face. -/
theorem sum_terms {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ B : ℝ≥0∞}
    (h : a₁+a₂+a₃+a₄+a₅+a₆+a₇+a₈+a₉+a₁₀+a₁₁+a₁₂+a₁₃+a₁₄ ≤ B) :
    (a₁ ≤ B ∧ a₂ ≤ B ∧ a₃ ≤ B ∧ a₄ ≤ B ∧ a₅ ≤ B ∧ a₆ ≤ B ∧ a₇ ≤ B) ∧
      a₈ ≤ B ∧ a₉+a₁₂ ≤ B ∧ a₁₀ ≤ B ∧ a₁₁ ≤ B ∧ a₁₃ ≤ B ∧ a₁₄ ≤ B := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> refine le_trans ?_ h
  case refine_9 =>
    refine le_trans (add_le_add_left ?_ _) (le_self_add.trans le_self_add)
    exact le_add_self.trans (le_self_add.trans le_self_add)
  all_goals repeat first | exact le_add_self | exact le_rfl | refine le_trans ?_ le_self_add

/-- A function bounded by `b` in `L⁴`. -/
structure Four (f : X → ℝ) (b : ℝ) : Prop where
  continuous : Continuous f
  bound : eLpNorm f 4 volume ≤ ENNReal.ofReal b

/-- The first-order term and the products of the incoming row at order minus one half. -/
theorem products_weak {ν g : X → ℝ} {x k : Fin 2 → Fin 2 → X → ℝ} {z : Fin 2 → X → ℝ} {b B : ℝ}
    (hb : 0 ≤ b) (hν : Four ν b) (hx : ∀ a c, Four (x a c) b) (hk : ∀ a c, Four (k a c) b)
    (hz : ∀ a, Four (z a) b) (hg : Weak (-(1/2)) g B) (a c : Fin 2) :
    Weak (-(1/2)) (fun y => 2 * g y + ((ν y * x a c y + 2 * (z a y * z c y)) +
      ∑ j, (2 * (k a j y * x j c y) + x a j y * x j c y))) (2*B + 9*(b*b)) := by
  have hp {f f' : X → ℝ} (h : Four f b) (h' : Four f' b) :
      Weak (-(1/2)) (fun y => f y * f' y) (b*b) :=
    product_negative h.continuous h'.continuous hb hb h.bound h'.bound
  have h := (hg.scale 2).add (((hp hν (hx a c)).add ((hp (hz a) (hz c)).scale 2)).add
    (Weak.sum₂ fun j => ((hp (hk a j) (hx j c)).scale 2).add (hp (hx a j) (hx j c))))
  refine h.mono (le_of_eq ?_)
  rw [abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  ring

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} {F : Face G v θ} {K h η : ℝ}
    {prof : Heat.Profiles}

theorem comp_two (S : ℝ × Space → Curvature.Chart.Form (ℝ × Space)) (z : ℝ × X) (a c : Fin 2) :
    F.comp (fun p => two (S p)) z ![a,c] = S (F.Φ z) (F.E z a) (F.E z c) := rfl

theorem comp_one (S : ℝ × Space → (ℝ × Space) →L[ℝ] ℝ) (z : ℝ × X) (a : Fin 2) :
    F.comp (fun p => one (S p)) z ![a] = S (F.Φ z) (F.E z a) := rfl

/-- The source of the incoming row in terms of components in the frame. -/
theorem source_entries (z : ℝ × X) (a c : Fin 2) : rowSource G.phase (F.Φ z) θ (F.E z) a c =
    2 * G.phase.DP θ (fun q => one (G.phase.jet q θ).zeta) (F.Φ z) (F.E z a) ![F.E z c] +
      (((G.phase.jet (F.Φ z) θ).nu * F.comp (fun p => two (G.phase.jet p θ).chi) z ![a,c] +
        2 * (F.comp (fun p => one (G.phase.jet p θ).zeta) z ![a] *
          F.comp (fun p => one (G.phase.jet p θ).zeta) z ![c])) +
      ∑ b, (2 * (F.comp (fun p => two (G.phase.jet p θ).eta) z ![a,b] *
          F.comp (fun p => two (G.phase.jet p θ).chi) z ![b,c]) +
        F.comp (fun p => two (G.phase.jet p θ).chi) z ![a,b] *
          F.comp (fun p => two (G.phase.jet p θ).chi) z ![b,c])) := by
  rw [rowSource,PositivePhase.rowB]
  simp only [comp_two,comp_one,add_mul,mul_assoc]

/-- The constant of the incoming row. -/
def incomingCost (K : ℝ) : ℝ := 2 * (halfCost 1 * (traceConstant K 1 * K)) + 36*K^2

section Source

variable (hb : F.Bounds K h η prof) {t : ℝ} (ht : t ∈ Icc 0 S)
include hb ht

theorem zeta_leaf (w : Word 1) :
    LeafBound (fun y => F.comp (fun p => one (G.phase.jet p θ).zeta) (t,y) w)
      (traceConstant K 1 * (K*η)) :=
  have h := hb.slices ⟨t,ht⟩
  F.comp_leafBound hb.slices hb.small (screen_tensor (zeta_screen G.phase) (mem_univ θ)) hb.lapse
    h.one (mul_nonneg (zero_le_one.trans h.one) h.size.1) (sum_terms hb.ordinary).2.2.1 ht w

/-- The components of the section derivative of the torsion. -/
theorem zeta_gradient (a c : Fin 2) :
    Weak (-(1/2)) (fun y => G.phase.DP θ (fun q => one (G.phase.jet q θ).zeta) (F.Φ (t,y))
      (F.E (t,y) a) ![F.E (t,y) c]) (halfCost 1 * (traceConstant K 1 * (K*η))) := by
  have hT := screen_tensor (zeta_screen G.phase) (mem_univ θ)
  have hg := gradient_half (P := F.slice hb.slices hb.small ⟨t,ht⟩)
    (f := fun w y => F.comp (fun p => one (G.phase.jet p θ).zeta) (t,y) w)
    (fun w => zeta_leaf hb ht w) a ![c]
  refine cast (congrArg (fun f => Weak (-(1/2)) f _) (funext fun y => ?_)) hg
  have hz : (t,y) ∈ ClosedData.cylinder 0 S X := ⟨ht,mem_univ _⟩
  have hd := F.comp_deriv hz hT (0,F.e t y a) ![c]
  have hw : DifferentiableWithinAt ℝ (fun z => F.comp (fun p => one (G.phase.jet p θ).zeta) z ![c])
      (ClosedData.cylinder 0 S X) (t,y) := (F.comp_smooth hz hT _).differentiableWithinAt (by simp)
  rw [F.tangent_space hz,(fderiv_section ht hw (F.e t y a)).2] at hd
  have h₅ (k : Fin 1) (j : Fin 2) : F.frameConn (t,y) (0,F.e t y a) (![c] k) j =
      (atTime F.setting ⟨t,ht⟩).omega y (F.e t y a) j (![c] k) :=
    F.frameConn_space ⟨t,ht⟩ y _ _ _
  simp only [h₅] at hd
  refine (sub_eq_iff_eq_add.mpr hd).trans (congrArg _ (funext fun i => ?_))
  fin_cases i
  rfl

/-- The source of the incoming row in the frame of the face. -/
theorem source_weak (a c : Fin 2) : Weak (-(1/2)) (fun y =>
    rowSource G.phase (F.Φ (t,y)) θ (F.E (t,y)) a c) (incomingCost K * η) := by
  have hs := hb.slices ⟨t,ht⟩
  have hη := hs.size
  have hB : 0 ≤ 2*(K*η) :=
    mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans hs.one) hη.1)
  obtain ⟨⟨h₁,h₂,h₃,-,-,-,h₇⟩,-⟩ := sum_terms hb.ordinary
  have hθ := PositivePhase.preferred_angle (G := ChartPlane) (mem_univ θ)
  have cν := F.section_continuous ht (f := fun p => (G.phase.jet p θ).nu)
    ((AngularGeometry.PositivePhase.comp_nu (P := G.phase)
      (chart_mem_maximalAtlas θ) hθ).regular hθ)
  have hf {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} (hT : G.phase.ScreenTensor θ T)
      (h : F.sectional (G.mag θ T) ≤ ENNReal.ofReal (K*η)) (w : Word r) :
      Four (fun y => F.comp T (t,y) w) (2*(K*η)) :=
    ⟨(F.section_smooth ht hT w).continuous,F.comp_four hb.slices hb.small ht h w⟩
  have fχ (a c : Fin 2) := hf (screen_tensor (chi_screen G.phase) (mem_univ θ)) h₁ ![a,c]
  have fk (a c : Fin 2) := hf (screen_tensor (eta_screen G.phase) (mem_univ θ)) h₂ ![a,c]
  have fζ (a : Fin 2) := hf (screen_tensor (zeta_screen G.phase) (mem_univ θ)) h₃ ![a]
  have fν : Four (fun y => (fun p => (G.phase.jet p θ).nu) (F.Φ (t,y))) (2*(K*η)) :=
    ⟨cν,F.scalar_four hb.slices hb.small ht (f := fun p => (G.phase.jet p θ).nu) h₇⟩
  have h := products_weak hB (ν := fun y => (G.phase.jet (F.Φ (t,y)) θ).nu)
    (g := fun y => G.phase.DP θ (fun q => one (G.phase.jet q θ).zeta) (F.Φ (t,y))
      (F.E (t,y) a) ![F.E (t,y) c])
    (x := fun a c y => F.comp (fun p => two (G.phase.jet p θ).chi) (t,y) ![a,c])
    (k := fun a c y => F.comp (fun p => two (G.phase.jet p θ).eta) (t,y) ![a,c])
    (z := fun a y => F.comp (fun p => one (G.phase.jet p θ).zeta) (t,y) ![a])
    fν fχ fk fζ (zeta_gradient hb ht a c) a c
  simp only [source_entries]
  refine h.mono ?_
  have h' : K^2*(η*η) ≤ K^2*η :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hη.1 hη.2) (sq_nonneg K)
  rw [incomingCost]
  linarith

/-- The components of the incoming derivative of the shear. -/
theorem shear_weak (w : Word 2) : Weak (-(1/2)) (fun y => F.comp (fun p =>
    G.phase.DP θ (fun q => two (chiHat G.phase q θ)) p (G.phase.B p θ)) (t,y) w)
      (2 * (incomingCost K * η)) := by
  have hs (a c : Fin 2) := source_weak hb ht a c
  have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
  have he (y : X) : F.comp (fun p => G.phase.DP θ (fun q => two (chiHat G.phase q θ)) p
      (G.phase.B p θ)) (t,y) w = (rowSource G.phase (F.Φ (t,y)) θ (F.E (t,y)) (w 0) (w 1) +
        rowSource G.phase (F.Φ (t,y)) θ (F.E (t,y)) (w 1) (w 0) - if w 0 = w 1 then
          ∑ b, rowSource G.phase (F.Φ (t,y)) θ (F.E (t,y)) b b else 0) / 2 := by
    have hz : (t,y) ∈ ClosedData.cylinder 0 S X := ⟨ht,mem_univ _⟩
    rw [← shear_incoming G.vacuum (p := F.Φ (t,y)) ht (mem_univ θ) (F.screenPair hz),F.comp_apply]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> rfl
  simp only [he]
  have h₀ := (hs 0 0).nonneg
  by_cases h : w 0 = w 1
  · simp only [h,if_true]
    refine (cast (congrArg (fun f => Weak (-(1/2)) f _) (funext fun y => ?_))
      ((((hs (w 1) (w 1)).add (hs (w 1) (w 1))).sub (Weak.sum₂ fun b => hs b b)).scale 2⁻¹)).mono ?_
    · ring
    · rw [abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
      linarith
  · simp only [h,if_false,sub_zero]
    refine (cast (congrArg (fun f => Weak (-(1/2)) f _) (funext fun y => ?_))
      (((hs (w 0) (w 1)).add (hs (w 1) (w 0))).scale 2⁻¹)).mono ?_
    · ring
    · rw [abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
      linarith

end Source

end Face

/-- `st:fd116-2:incoming`. The incoming derivative of the shear is small in `H^{-1/2}` on every
section, in the parallel frame and for the unweighted Euclidean measure. The constant depends on
the constant of the hypotheses alone, and is chosen before the slab, the phase, the face and the
sizes. -/
theorem incoming_trace (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere}
    (F : Face G v θ) {h η : ℝ} {prof : Heat.Profiles}, F.Bounds K h η prof →
      ⨆ t ∈ Icc 0 S, listSize (-(1/2)) (fun (w : Word 2) (y : X) => F.comp (fun p =>
        G.phase.DP θ (fun q => two (chiHat G.phase q θ)) p (G.phase.B p θ)) (t,y) w) ≤
          ENNReal.ofReal (C*η) := by
  refine ⟨max 1 (4 * Face.incomingCost K),lt_max_of_lt_left one_pos,
    fun {S G v θ} F {h η prof} hb => iSup₂_le fun t ht => ?_⟩
  have hη := (hb.slices ⟨t,ht⟩).size.1
  have h₀ := (Face.shear_weak hb ht ![0,0]).nonneg
  have h₁ (w : Word 2) := (Face.shear_weak hb ht w).size_le
  refine le_trans (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun w _ =>
    pow_le_pow_left₀ zero_le (h₁ w) 2) (by norm_num)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    ← ENNReal.ofReal_pow h₀,nsmul_eq_mul]
  have h₂ : ((2^2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2*(Face.incomingCost K*η))^2) =
      ENNReal.ofReal ((4*(Face.incomingCost K*η))^2) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  rw [h₂,ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hη

end Curvature.Optical.MassiveShear
