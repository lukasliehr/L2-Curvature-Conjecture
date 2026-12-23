import Curvature.Optical.Massive.Rows.Second
import Curvature.Optical.MassiveShear.Differentiation.Statement
import Curvature.Optical.MassiveShear.NormalBounds

/-!
# The radial commutator of the block in components

For `st:fd116-2:transverse`. In the parallel frame the commutator `[D_{bN},D](X,-iV)` is the
contraction of a gradient. The entry in the direction `e_i` consists of `-K_Z(e_i,e_c)∇_c` and a
multiple of the turn of the fibre. The multiple is a component of the curvature `r_Z` up to a
product of the normal maps.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space)
open Function (update)
open Massive (W₂ W₂_ext block₂ S₂_diag S₂_off S₂_first S₂_second)
open Sharp (X)
open Sharp.Frame (Word)
open Sobolev (Gradient)

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

/-- The entry `K_Z(e_i,e_c)`. -/
def rate (i c : Fin 2) : ℝ := KZ G.phase (C.Φ y) θ (C.E y i) (C.E y c)

/-- The entry `g(J_{Z,e_i}e_l,e_c)`. -/
def turn (i l c : Fin 2) : ℝ :=
  G.slab.metric (C.Φ y) (JZ G.phase (C.Φ y) θ (C.E y i) (C.E y l)) (C.E y c)

theorem rate_eq (i c : Fin 2) : C.rate y i c = KZ G.phase (C.Φ y) θ (C.E y i) (C.E y c) := by
  rw [rate]

theorem turn_eq (i l c : Fin 2) : C.turn y i l c =
    G.slab.metric (C.Φ y) (JZ G.phase (C.Φ y) θ (C.E y i) (C.E y l)) (C.E y c) := by
  rw [turn]

theorem metric_symm (Y Y' : ℝ × Space) :
    G.slab.metric (C.Φ y) Y Y' = G.slab.metric (C.Φ y) Y' Y :=
  (G.phase.laws (p := C.Φ y) C.time (mem_univ θ)).symm Y Y'

theorem turn_neg (i l c : Fin 2) : C.turn y i l c = -C.turn y i c l := by
  rw [turn_eq,turn_eq,C.metric_symm]
  exact JZ_skew (P := G.phase) (p := C.Φ y) (θ := θ) C.time (mem_univ θ) _ _ _

theorem turn_diag (i l : Fin 2) : C.turn y i l l = 0 := by linarith [C.turn_neg y i l l]

/-- The gradient whose contraction is the radial commutator of the block. -/
def radialGradient (w : X → W₂) : Gradient 2 W₂ := WithLp.toLp 2 fun i =>
  -(∑ c, C.rate y i c • block₂.grad C.L w y c) + C.turn y i 0 1 • block₂.S (w y)

/-- The components of the radial commutator of a screen tensor in the parallel frame. -/
theorem commutator_entries {r : ℕ} {F : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hF : G.phase.ScreenField F) (i : Fin 2) (w : Word r) :
    radialCommutator G.phase F (C.Φ y) θ (Fin.cons (C.E y i) fun k => C.E y (w k)) =
      -(∑ c, C.rate y i c *
        G.phase.DP θ (fun p => F p θ) (C.Φ y) (C.E y c) fun k => C.E y (w k)) -
      ∑ k, ∑ c, C.turn y i (w k) c * C.entry (fun p => F p θ) (update w k c) y := by
  simp only [rate_eq,turn_eq]
  have h := C.screenPair y
  have hL := G.phase.laws C.time (mem_univ θ) (p := C.Φ y)
  have hK (Y : ℝ × Space) : KZ G.phase (C.Φ y) θ (C.E y i) (G.phase.proj (C.Φ y) θ Y) =
      KZ G.phase (C.Φ y) θ (C.E y i) Y :=
    congrArg (G.phase.b (C.Φ y) θ * ·) (hL.theta_proj_right (C.E y i) Y)
  have hd (Y : ℝ × Space) : G.phase.DP θ (fun p => F p θ) (C.Φ y) Y =
      ((pullL (G.phase.proj (C.Φ y) θ)).comp (G.slab.covT (C.Φ y) fun p' =>
        AngularGeometry.pull (G.phase.proj p' θ) (F p' θ))) Y := rfl
  rw [radialCommutator_apply C.time (mem_univ θ) G.vacuum hF,Fin.cons_zero,Fin.tail_cons]
  refine congrArg₂ (· - ·) (congrArg _ ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [h.sharp C.time (mem_univ θ) hK,hd,map_sum,_root_.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]
    rfl
  · rw [Fin.cons_succ]
    exact C.slot_frame y (screen_tensor hF (mem_univ θ)) w k _

variable {T₂ : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {T₁ : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

theorem commutator_two (hF : G.phase.ScreenField T₂) (i a c : Fin 2) {m : Fin (2+1) → ℝ × Space}
    (hm : ∀ k, m k = (Fin.cons (C.E y i) fun k => C.E y (![a,c] k) : Fin (2+1) → ℝ × Space) k) :
    radialCommutator G.phase T₂ (C.Φ y) θ m =
      -(∑ j, C.rate y i j *
        G.phase.DP θ (fun p => T₂ p θ) (C.Φ y) (C.E y j) ![C.E y a,C.E y c]) -
      (∑ j, C.turn y i a j * C.entry (fun p => T₂ p θ) ![j,c] y +
        ∑ j, C.turn y i c j * C.entry (fun p => T₂ p θ) ![a,j] y) := by
  have e₂ : ![C.E y a,C.E y c] = fun k => C.E y (![a,c] k) := by
    funext k
    fin_cases k <;> rfl
  have e₃ (j : Fin 2) : update ![a,c] 0 j = ![j,c] := by
    funext k
    fin_cases k <;> rfl
  have e₄ (j : Fin 2) : update ![a,c] 1 j = ![a,j] := by
    funext k
    fin_cases k <;> rfl
  obtain rfl := funext hm
  rw [C.commutator_entries y hF i ![a,c],e₂,Fin.sum_univ_two (f := fun k => ∑ j, _)]
  simp only [e₃,e₄]
  rfl

theorem commutator_one (hF : G.phase.ScreenField T₁) (i a : Fin 2) {m : Fin (1+1) → ℝ × Space}
    (hm : ∀ k, m k = (Fin.cons (C.E y i) fun k => C.E y (![a] k) : Fin (1+1) → ℝ × Space) k) :
    radialCommutator G.phase T₁ (C.Φ y) θ m =
      -(∑ j, C.rate y i j *
        G.phase.DP θ (fun p => T₁ p θ) (C.Φ y) (C.E y j) ![C.E y a]) -
      ∑ j, C.turn y i a j * C.entry (fun p => T₁ p θ) ![j] y := by
  have e₂ : ![C.E y a] = fun k => C.E y (![a] k) := by
    funext k
    fin_cases k
    rfl
  have e₃ (j : Fin 2) : update ![a] 0 j = ![j] := by
    funext k
    fin_cases k
    rfl
  obtain rfl := funext hm
  rw [C.commutator_entries y hF i ![a],e₂,Fin.sum_univ_one (f := fun k => ∑ j, _)]
  simp only [e₃]
  rfl

/-- The turn of the fibre in all components. -/
theorem turn_tensor (u : W₂) (a c : Fin 2) : (block₂.S u).ofLp.1.val ![a,c] =
    if a = c then (if a = 0 then -2 else 2) * u.ofLp.1.val ![0,1] else
      2 * u.ofLp.1.val ![0,0] := by
  have hp := (block₂.S u).ofLp.1.property
  have hp₂ := hp.2
  rw [Fin.sum_univ_two] at hp₂
  fin_cases a <;> fin_cases c
  · exact S₂_diag u
  · exact S₂_off u
  · exact (hp.1 1 0).trans (S₂_off u)
  · refine (eq_neg_of_add_eq_zero_right hp₂).trans ?_
    rw [S₂_diag]
    simp

theorem turn_covector (u : W₂) (a : Fin 2) :
    (block₂.S u).ofLp.2 a = if a = 0 then -u.ofLp.2 1 else u.ofLp.2 0 := by
  fin_cases a
  · exact S₂_first u
  · exact S₂_second u

theorem radialGradient_entry (w : X → W₂) (i : Fin 2) : C.radialGradient y w i =
    -(C.rate y i 0 • block₂.grad C.L w y 0 + C.rate y i 1 • block₂.grad C.L w y 1) +
      C.turn y i 0 1 • block₂.S (w y) := by
  change -(∑ c, C.rate y i c • block₂.grad C.L w y c) + _ = _
  rw [Fin.sum_univ_two]

theorem turn_off (i : Fin 2) : (C.turn y i 1 0 : ℂ) = -(C.turn y i 0 1 : ℂ) := by
  rw [C.turn_neg y i 1 0,Complex.ofReal_neg]

theorem turn_zero (i l : Fin 2) : (C.turn y i l l : ℂ) = 0 := by
  rw [C.turn_diag,Complex.ofReal_zero]

theorem index_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega

section Entries

variable (hT₂ : G.phase.ScreenField T₂) (hT₁ : G.phase.ScreenField T₁)
    (hs : ∀ y, (G.phase.jet (C.Φ y) θ).stf (T₂ (C.Φ y) θ) = T₂ (C.Φ y) θ)
include hT₂ hT₁ hs

theorem radial_tensor (i a c : Fin 2) :
    (C.radialGradient y (C.tensors (fun p => T₂ p θ) fun p => T₁ p θ) i).ofLp.1.val ![a,c] =
      ((-(∑ j, C.rate y i j *
        G.phase.DP θ (fun p => T₂ p θ) (C.Φ y) (C.E y j) ![C.E y a,C.E y c]) -
      (∑ j, C.turn y i a j * C.entry (fun p => T₂ p θ) ![j,c] y +
        ∑ j, C.turn y i c j * C.entry (fun p => T₂ p θ) ![a,j] y) : ℝ) : ℂ) := by
  have t₂ := screen_tensor hT₂ (mem_univ θ)
  have t₁ := screen_tensor hT₁ (mem_univ θ)
  rw [radialGradient_entry]
  have hg (i : Fin 2) := (C.grad_tensors y t₂ t₁ hs i).1 a c
  set w := C.tensors (fun p => T₂ p θ) fun p => T₁ p θ with hw
  obtain ⟨q,hq⟩ : ∃ q : Fin 2 → Fin 2 → ℂ, ∀ a c, (w y).ofLp.1.val ![a,c] = q a c :=
    ⟨_,fun _ _ => rfl⟩
  have hv (a c : Fin 2) : (C.entry (fun p => T₂ p θ) ![a,c] y : ℂ) = q a c := by
    refine Eq.trans ?_ ((C.pair_tensor y (t₂.screen (C.Φ y) C.time) (hs y) a c).symm.trans (hq a c))
    rw [entry]
    congr 2
    funext k
    fin_cases k <;> rfl
  have hu := (w y).ofLp.1.property
  have hu₁ : q 1 0 = q 0 1 := (hq 1 0).symm.trans ((hu.1 1 0).trans (hq 0 1))
  have hu₂ : q 1 1 = -q 0 0 := by
    have he := hu.2
    rw [Fin.sum_univ_two,hq,hq] at he
    exact eq_neg_of_add_eq_zero_right he
  change -(C.rate y i 0 • (block₂.grad C.L w y 0).ofLp.1.val ![a,c] +
    C.rate y i 1 • (block₂.grad C.L w y 1).ofLp.1.val ![a,c]) +
      C.turn y i 0 1 • (block₂.S (w y)).ofLp.1.val ![a,c] = _
  rw [hg,hg,turn_tensor,hq,hq]
  simp only [Fin.sum_univ_two,Complex.real_smul]
  push_cast
  simp only [hv]
  have ht := C.turn_off y i
  have h₀ := C.turn_zero y i
  obtain rfl | rfl := index_cases a <;> obtain rfl | rfl := index_cases c <;>
    simp only [h₀,ht,hu₁,hu₂,if_true,zero_ne_one,one_ne_zero,if_false] <;> ring

theorem radial_covector (i a : Fin 2) :
    (C.radialGradient y (C.tensors (fun p => T₂ p θ) fun p => T₁ p θ) i).ofLp.2 a =
      ((-(∑ j, C.rate y i j *
        G.phase.DP θ (fun p => T₁ p θ) (C.Φ y) (C.E y j) ![C.E y a]) -
      ∑ j, C.turn y i a j * C.entry (fun p => T₁ p θ) ![j] y : ℝ) : ℂ) := by
  have t₂ := screen_tensor hT₂ (mem_univ θ)
  have t₁ := screen_tensor hT₁ (mem_univ θ)
  rw [radialGradient_entry]
  have hg (i : Fin 2) := (C.grad_tensors y t₂ t₁ hs i).2 a
  set w := C.tensors (fun p => T₂ p θ) fun p => T₁ p θ with hw
  obtain ⟨q,hq⟩ : ∃ q : Fin 2 → ℂ, ∀ a, (w y).ofLp.2 a = q a := ⟨_,fun _ => rfl⟩
  have hv (a : Fin 2) : (C.entry (fun p => T₁ p θ) ![a] y : ℂ) = q a := by
    refine Eq.trans ?_ ((C.pair_covector y a).symm.trans (hq a))
    rw [entry]
    congr 2
    funext k
    fin_cases k
    rfl
  change -(C.rate y i 0 • (block₂.grad C.L w y 0).ofLp.2 a +
    C.rate y i 1 • (block₂.grad C.L w y 1).ofLp.2 a) +
      C.turn y i 0 1 • (block₂.S (w y)).ofLp.2 a = _
  rw [hg,hg,turn_covector,hq,hq]
  simp only [Fin.sum_univ_two,Complex.real_smul]
  push_cast
  simp only [hv]
  have ht := C.turn_off y i
  have h₀ := C.turn_zero y i
  obtain rfl | rfl := index_cases a <;>
    simp only [h₀,ht,if_true,one_ne_zero,if_false] <;> ring

/-- The radial commutator of the block on a pair of real tensors. -/
theorem bracket_tensors :
    C.pair (G.radialBracket T₂ T₁ (C.Φ y) θ).1 (G.radialBracket T₂ T₁ (C.Φ y) θ).2 y =
      block₂.A (C.radialGradient y (C.tensors (fun p => T₂ p θ) fun p => T₁ p θ)) := by
  obtain ⟨hA₂,hA₁⟩ := block_symbol (P := G.phase) (p := C.Φ y) C.time (mem_univ θ)
    (C.screenPair y) (radialCommutator_screen C.time (mem_univ θ) T₂)
    (radialCommutator_screen C.time (mem_univ θ) T₁)
    (fun i a c => (C.radial_tensor y hT₂ hT₁ hs i a c).trans (by
      rw [C.commutator_two y hT₂ i a c fun k => by fin_cases k <;> rfl]))
    (fun i a => (C.radial_covector y hT₂ hT₁ hs i a).trans (by
      rw [C.commutator_one y hT₁ i a fun k => by fin_cases k <;> rfl]))
  exact (C.pair_ext y hA₂ hA₁).symm

end Entries

theorem radialGradient_combine {u v : X → W₂} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (c : ℂ) : C.radialGradient y (u + c • v) =
      C.radialGradient y u + c • C.radialGradient y v := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.add_apply,PiLp.smul_apply]
  simp only [radialGradient_entry]
  have hc : ContDiff ℝ ∞ (c • v) := hv.const_smul c
  rw [block₂.grad_add C.L.coordinates hu hc,block₂.grad_smul C.L.coordinates hv]
  simp only [Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,map_add,map_smul,smul_add,
    smul_neg,smul_comm c]
  abel

theorem commutator_zero {r : ℕ} (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) :
    radialCommutator G.phase (fun _ _ => (0 : (ℝ × Space) [×r]→L[ℝ] ℝ)) p θ = 0 := by
  ext m
  rw [radialCommutator_apply hp (mem_univ θ) G.vacuum ScreenField.zero,DP_zero _ hp]
  simp

omit C in
theorem bracket_fst (p : ℝ × Space) : (G.radialBracket T₂ T₁ p θ).1 =
    √2 • -(G.phase.jet p θ).stf (radialCommutator G.phase T₁ p θ) := by
  rw [Geometry.radialBracket,contraction]

omit C in
theorem bracket_snd (p : ℝ × Space) : (G.radialBracket T₂ T₁ p θ).2 =
    √2 • G.slab.contract p 0 0 (radialCommutator G.phase T₂ p θ) := by
  rw [Geometry.radialBracket,contraction]

/-- The commutator `[D_{bN},D](X,-iV)` is the contraction of the radial gradient. -/
theorem commuted_eq (hT₂ : G.phase.ScreenField T₂) (hT₁ : G.phase.ScreenField T₁)
    (hs : ∀ y, (G.phase.jet (C.Φ y) θ).stf (T₂ (C.Φ y) θ) = T₂ (C.Φ y) θ) :
    C.imagePair (G.radialBracket T₂ T₁ (C.Φ y) θ).1 (G.radialBracket T₂ T₁ (C.Φ y) θ).2 y =
      block₂.A (C.radialGradient y (C.skew (fun p => T₂ p θ) fun p => T₁ p θ)) := by
  have z₂ : G.phase.ScreenField fun _ _ => (0 : (ℝ × Space) [×2]→L[ℝ] ℝ) := ScreenField.zero
  have z₁ : G.phase.ScreenField fun _ _ => (0 : (ℝ × Space) [×1]→L[ℝ] ℝ) := ScreenField.zero
  have hz (p : ℝ × Space) : (G.phase.jet p θ).stf (0 : (ℝ × Space) [×2]→L[ℝ] ℝ) = 0 := by
    simpa using AngularGeometry.Jet.stf_sub (j := G.phase.jet p θ) 0 0
  have e₁ := C.bracket_tensors y hT₂ z₁ hs
  have e₂ := C.bracket_tensors y z₂ hT₁ fun y => hz (C.Φ y)
  rw [bracket_fst,commutator_zero _ C.time,hz,neg_zero,smul_zero,bracket_snd] at e₁
  rw [bracket_snd,commutator_zero _ C.time,AngularGeometry.NormalSlab.contract,map_zero,
    smul_zero,bracket_fst] at e₂
  have h₁ := C.tensors_smooth (screen_tensor hT₂ (mem_univ θ)) (screen_tensor z₁ (mem_univ θ))
  have h₂ := C.tensors_smooth (screen_tensor z₂ (mem_univ θ)) (screen_tensor hT₁ (mem_univ θ))
  rw [skew_eq,sub_eq_add_neg,← neg_smul,C.radialGradient_combine y h₁ h₂,map_add,map_smul,← e₁,
    ← e₂,imagePair,neg_smul,← sub_eq_add_neg,bracket_fst,bracket_snd]

end Sheet

end Curvature.Optical.MassiveShear
