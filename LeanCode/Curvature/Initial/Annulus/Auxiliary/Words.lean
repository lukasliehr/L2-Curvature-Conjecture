import Curvature.Initial.Annulus.Auxiliary.Basic
import Curvature.Parabolic.Graph.CoefficientMap.Words

/-!
# Bounds for all Cartesian words up to a fixed order

For Lemma 46.3(5), `st:initial-defects:aux`, a single bound controls
all the words of length at most m on the shell. The bilinear estimate
retains a small factor on either side, also at order zero.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Parabolic.Graph (Ambient)
open Parabolic.Graph.Coefficient (directional_smooth directional_post)
open Sobolev (axis directional)

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Ambient → F} {g : Ambient → G} {m : ℕ} {a b : ℝ}

def part (i : Fin 3) (f : Ambient → F) (x : Ambient) := fderiv ℝ f x (axis i)

theorem append (l : List (Fin 3)) (i : Fin 3) (f : Ambient → F) :
    directional ((l ++ [i]).map axis) f = directional (l.map axis) (part i f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,List.map_cons,List.map_cons,directional,ih]; rfl

structure Bound (m : ℕ) (f : Ambient → F) (a : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg : 0 ≤ a
  le : ∀ l : List (Fin 3), l.length ≤ m → ∀ x ∈ shell, ‖directional (l.map axis) f x‖ ≤ a

namespace Bound

theorem mono (hf : Bound m f a) {n : ℕ} (hn : n ≤ m) (ha : a ≤ b) : Bound n f b :=
  ⟨hf.smooth,hf.nonneg.trans ha,fun l hl x hx => (hf.le l (hl.trans hn) x hx).trans ha⟩

theorem value (hf : Bound m f a) {x : Ambient} (hx : x ∈ shell) : ‖f x‖ ≤ a :=
  hf.le [] (Nat.zero_le _) x hx

theorem lower (hf : Bound (m+1) f a) : Bound m f a := hf.mono (Nat.le_succ m) le_rfl

theorem diff (hf : Bound (m+1) f a) (i : Fin 3) : Bound m (part i f) a := by
  refine ⟨(hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const,hf.nonneg,?_⟩
  intro l hl x hx
  rw [← append]
  exact hf.le _ (by simpa) x hx

theorem zero (hf : ContDiff ℝ ∞ f) (ha : 0 ≤ a) (h : ∀ x ∈ shell, ‖f x‖ ≤ a) :
    Bound 0 f a := by
  refine ⟨hf,ha,fun l hl => ?_⟩
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)]
  exact h

theorem step (hf : ContDiff ℝ ∞ f) (ha : 0 ≤ a) (h : ∀ x ∈ shell, ‖f x‖ ≤ a)
    (hd : ∀ i, Bound m (part i f) a) : Bound (m+1) f a := by
  refine ⟨hf,ha,fun l hl x hx => ?_⟩
  cases l using List.reverseRecOn with
  | nil => exact h x hx
  | append_singleton l i =>
    rw [append]
    exact (hd i).le l (by simpa using hl) x hx

theorem const (m : ℕ) (v : F) : Bound m (fun _ => v) ‖v‖ := by
  refine ⟨contDiff_const,norm_nonneg _,fun l _ x _ => ?_⟩
  have he (l : List (Fin 3)) : ∃ c, directional (l.map axis) (fun _ : Ambient => v) =
      fun _ => c := by
    induction l with
    | nil => exact ⟨v,rfl⟩
    | cons i l ih =>
      obtain ⟨c,hc⟩ := ih
      exact ⟨0,by simp [directional,hc]⟩
  cases l with
  | nil => exact le_rfl
  | cons i l =>
    obtain ⟨c,hc⟩ := he l
    simp [directional,hc]

theorem add {u : Ambient → F} (hf : Bound m f a) (hu : Bound m u b) :
    Bound m (fun x => f x + u x) (a+b) := by
  refine ⟨hf.smooth.add hu.smooth,add_nonneg hf.nonneg hu.nonneg,fun l hl x hx => ?_⟩
  have he (v : List Ambient) : directional v (fun x => f x + u x) =
      fun x => directional v f x + directional v u x := by
    induction v with
    | nil => rfl
    | cons i v ih =>
      funext y
      rw [directional,ih]
      exact DFunLike.congr_fun ((((directional_smooth hf.smooth v).differentiable (by simp) y).hasFDerivAt.add ((directional_smooth hu.smooth v).differentiable (by simp) y).hasFDerivAt).fderiv) i
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (hf.le _ hl x hx) (hu.le _ hl x hx))

theorem post (hf : Bound m f a) (L : F →L[ℝ] G) : Bound m (L ∘ f) (‖L‖*a) := by
  refine ⟨L.contDiff.comp hf.smooth,mul_nonneg (norm_nonneg _) hf.nonneg,fun l hl x hx => ?_⟩
  rw [directional_post L hf.smooth,Function.comp_apply]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.le _ hl x hx) (norm_nonneg _))

theorem neg (hf : Bound m f a) : Bound m (fun x => -f x) a := by
  have h := hf.post (-ContinuousLinearMap.id ℝ F)
  refine h.mono le_rfl ?_
  rw [norm_neg]
  exact mul_le_of_le_one_left hf.nonneg ContinuousLinearMap.norm_id_le

theorem sub {u : Ambient → F} (hf : Bound m f a) (hu : Bound m u b) :
    Bound m (fun x => f x - u x) (a+b) := by
  simp only [sub_eq_add_neg]
  exact hf.add hu.neg

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) (hf : Bound m f a) (hg : Bound m g b) :
    Bound m (fun x => L (f x) (g x)) (2^m * ‖L‖ * a * b) := by
  have hv (n : ℕ) {u : Ambient → F} {v : Ambient → G}
      (hu : Bound n u a) (hv : Bound n v b) (x) (hx : x ∈ shell) :
      ‖L (u x) (v x)‖ ≤ 2^n * ‖L‖ * a * b := by
    refine (L.le_opNorm₂ _ _).trans ?_
    have ha := hu.nonneg
    have hb := hv.nonneg
    gcongr
    · exact le_mul_of_one_le_left (norm_nonneg L) (one_le_pow₀ (by norm_num))
    · exact hu.value hx
    · exact hv.value hx
  induction m generalizing f g with
  | zero =>
    have ha := hf.nonneg
    have hb := hg.nonneg
    exact zero ((L.contDiff.comp hf.smooth).clm_apply hg.smooth) (by positivity) (hv 0 hf hg)
  | succ m ih =>
    have ha := hf.nonneg
    have hb := hg.nonneg
    refine step ((L.contDiff.comp hf.smooth).clm_apply hg.smooth)
      (by positivity) (hv _ hf hg) fun i => ?_
    have he : part i (fun x => L (f x) (g x)) =
        fun x => L (f x) (part i g x) + L (part i f x) (g x) := by
      funext x
      have du := (hf.smooth.differentiable (by simp) x).hasFDerivAt
      have dv := (hg.smooth.differentiable (by simp) x).hasFDerivAt
      exact DFunLike.congr_fun (((L.hasFDerivAt.comp x du).clm_apply dv).fderiv) (axis i)
    rw [he]
    have h₁ := ih hf.lower (hg.diff i)
    have h₂ := ih (hf.diff i) hg.lower
    exact (h₁.add h₂).mono le_rfl (by rw [pow_succ]; exact le_of_eq (by ring))

end Bound
end Curvature.Initial.Annulus.Auxiliary
