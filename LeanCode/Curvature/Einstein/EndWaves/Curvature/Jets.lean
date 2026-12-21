import Curvature.Einstein.EndWaves.Curvature.Weights

/-!
# Uniform estimates with a separate count of time derivatives

For `st:fe001-1:waves`, store an estimate for each ordered list of
directions. The total length and the number of zero labels are bounded
separately. Commutation of constant directions on the open slab lets
us put a time label next to the original field.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

noncomputable section

namespace Curvature.Einstein.EndWaves.Ambient
open Iteration (openSlab isOpen_openSlab)
open Sobolev (axis directional)

variable {p n m k r : ℕ} {M : ℝ} {V W Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Sample p M → ℝ} {F G : Family p M V} {H : Family p M W}

def Smooth (F : Family p M V) : Prop :=
  ∀ s, ContDiffOn ℝ ∞ (F s) (openSlab s.T)

def δ (i : Fin 4) (F : Family p M V) : Family p M V :=
  fun s z => fderiv ℝ (F s) z (axis i)

theorem Smooth.step (hF : Smooth F) (i : Fin 4) : Smooth (δ i F) :=
  fun s => ((hF s).fderiv_of_isOpen (isOpen_openSlab s.T)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem Smooth.diff (hF : Smooth F) (s : Sample p M) {z : X} (hz : z ∈ openSlab s.T) :
    DifferentiableAt ℝ (F s) z :=
  ((hF s).contDiffAt ((isOpen_openSlab _).mem_nhds hz)).differentiableAt (by simp)

theorem Smooth.map (hF : Smooth F) (L : V →L[ℝ] W) : Smooth (fun s z => L (F s z)) :=
  fun s => L.contDiff.comp_contDiffOn (hF s)

/-- This list is read from the innermost derivative outwards. -/
def derivs : List (Fin 4) → Family p M V → Family p M V
  | [], F => F
  | i::L, F => derivs L (δ i F)

theorem derivs_eq (L : List (Fin 4)) (s : Sample p M) :
    derivs L F s = directional (L.reverse.map axis) (F s) := by
  have ha (l : List X) (v : X) (f : X → V) :
      directional (l ++ [v]) f = directional l (fun x => fderiv ℝ f x v) := by
    induction l with
    | nil => rfl
    | cons w l ih => simp only [List.cons_append,directional,ih]
  induction L generalizing F with
  | nil => rfl
  | cons i L ih =>
    rw [derivs,ih,List.reverse_cons,List.map_append,List.map_singleton,ha]
    rfl

theorem derivs_perm (hf : Smooth F) {L L' : List (Fin 4)} (h : L.Perm L') (s : Sample p M) :
    derivs L F s s.z = derivs L' F s s.z := by
  rw [derivs_eq,derivs_eq]
  exact Sobolev.directional_perm (isOpen_openSlab _)
    ((hf s).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
    le_rfl (((List.reverse_perm L).trans (h.trans (List.reverse_perm L').symm)).map axis) s.mem

structure Jet (Z : Sample p M → ℝ) (k r n : ℕ) (F : Family p M V) : Prop where
  smooth : Smooth F
  est : ∀ L : List (Fin 4), L.length ≤ k → L.count 0 ≤ r →
    Bound Z (n + L.length) (derivs L F)

theorem Jet.base (h : Jet Z k r n F) : Bound Z n F := h.est [] (by simp) (by simp)

theorem Jet.restrict (h : Jet Z k r n F) {l t : ℕ} (hl : l ≤ k) (ht : t ≤ r) :
    Jet Z l t n F :=
  ⟨h.smooth,fun L hL h₀ => h.est L (hL.trans hl) (h₀.trans ht)⟩

theorem Jet.step (h : Jet Z (k+1) r n F) (i : Fin 4) {t : ℕ}
    (ht : t + (if i = 0 then 1 else 0) ≤ r) :
    Jet Z k t (n+1) (δ i F) := by
  refine ⟨h.smooth.step i, fun L hL h₀ => ?_⟩
  have h' := h.est (i::L) (by simp [hL]) (by
    simp only [List.count_cons,beq_iff_eq]
    split <;> split_ifs at ht <;> omega)
  rw [show (n+1) + L.length = n + (i::L).length by simp; omega]
  exact h'

theorem Jet.of_zero (h : Smooth F) (h₀ : Bound Z n F) : Jet Z 0 r n F := by
  refine ⟨h,fun L hL _ => ?_⟩
  obtain rfl : L = [] := by simpa using hL
  exact h₀

theorem Jet.of_step (h : Smooth F) (h₀ : Bound Z n F)
    (hs : ∀ (i : Fin 4) (t : ℕ), t + (if i = 0 then 1 else 0) ≤ r →
      Jet Z k t (n+1) (δ i F)) : Jet Z (k+1) r n F := by
  refine ⟨h,fun L hL hT => ?_⟩
  cases L with
  | nil => exact h₀
  | cons i L =>
    have ht : L.count 0 + (if i = 0 then 1 else 0) ≤ r := by
      simpa only [List.count_cons,beq_iff_eq] using hT
    have hh := (hs i _ ht).est L (by simpa using hL) le_rfl
    rw [show n + (i::L).length = (n+1) + L.length by simp; omega]
    exact hh

theorem Jet.congr (hf : Jet Z k r n F)
    (he : ∀ s, EqOn (G s) (F s) (openSlab s.T)) : Jet Z k r n G := by
  refine ⟨fun s => (hf.smooth s).congr (he s),fun L hL hT => ?_⟩
  refine (hf.est L hL hT).congr fun s => ?_
  have h (L : List (Fin 4)) {F G : Family p M V}
      (he : EqOn (G s) (F s) (openSlab s.T)) :
      EqOn (derivs L G s) (derivs L F s) (openSlab s.T) := by
    induction L generalizing F G with
    | nil => exact he
    | cons i L ih =>
      apply ih (F := δ i F) (G := δ i G)
      intro z hz
      exact DFunLike.congr_fun (he.eventuallyEq_of_mem
        ((isOpen_openSlab s.T).mem_nhds hz)).fderiv_eq (axis i)
  exact (h L (he s) s.mem).symm

end Curvature.Einstein.EndWaves.Ambient
