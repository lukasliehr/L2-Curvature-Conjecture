import Curvature.Initial.ShellRound.Basic
import Curvature.Initial.ShellAngular.Chain

/-!
# Ordered derivatives before and after the horizontal restriction

The angular coordinates remain fixed while differentiating in
space. In the joint derivative the parameter slots occur after
the Cartesian slots. Bounds for the ordering include the cases
of no Cartesian slots and of no angular slots.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.ShellRound
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis directional)
open ShellInverse (angle rep)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {V : Seed} {w : Sphere} {x : Ambient} {j l : ℕ}

open ShellInverse (region open_region)
open ShellAngular (dd)

abbrev Letters := List (Fin 3)
def axes (b : Fin j → Fin 3) : List Ambient := List.ofFn (axis ∘ b)

section Calculus
variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f f' : E → G} {Ω : Set E} {p : E}

theorem smooth_word (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (l : List E) :
    ContDiffOn ℝ ∞ (directional l f) Ω := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem derivative_congr (he : f =ᶠ[𝓝 p] f') (l : List E) :
    directional l f =ᶠ[𝓝 p] directional l f' := by
  induction l with
  | nil => exact he
  | cons i l ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ hz => DFunLike.congr_fun hz i

theorem derivative_post (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (L : G →L[ℝ] H) (l : List E) :
    EqOn (directional l (L ∘ f)) (L ∘ directional l f) Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    intro y hy
    have hh := ((smooth_word ho hf l).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    change fderiv ℝ (directional l _) y v = _
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hy)).fderiv_eq]
    exact DFunLike.congr_fun (L.hasFDerivAt.comp y hh.hasFDerivAt).fderiv v

theorem derivative_sum (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hf' : ContDiffOn ℝ ∞ f' Ω) (l : List E) :
    EqOn (directional l (fun y => f y + f' y)) (directional l f + directional l f') Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    intro y hy
    have hh := ((smooth_word ho hf l).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    have hh' := ((smooth_word ho hf' l).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    change fderiv ℝ (directional l _) y v = _
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hy)).fderiv_eq]
    exact DFunLike.congr_fun (hh.hasFDerivAt.add hh'.hasFDerivAt).fderiv v

end Calculus

variable {f : Source → ℝ} {c : Plane} {K : ℝ}

theorem slice_word (hf : ContDiffOn ℝ ∞ f region) (hc : c ∈ ball (0:Plane) 1) (l : Letters) :
    EqOn (directional (l.map axis) (fun y => f (y,c)))
      (fun y => directional (l.map xAxis) f (y,c)) (ball (0:Ambient) (7/4:ℝ)) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro y hy
    have hh := ((smooth_word open_region hf (l.map xAxis)).contDiffAt
      (open_region.mem_nhds (show (y,c) ∈ region from ⟨hy,hc⟩))).differentiableAt (by simp)
    change fderiv ℝ (directional (l.map axis) _) y (axis i) = _
    rw [(ih.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq]
    exact DFunLike.congr_fun (hh.hasFDerivAt.comp (f := fun z => (z,c)) y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y c)).fderiv (axis i)

private theorem append (v z : List Source) (f : Source → ℝ) :
    directional (v ++ z) f = directional v (directional z f) := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append,directional,ih]

def word (b : Fin j → Fin 3) (a : List (Fin 2)) : List Letter :=
  (List.ofFn b).map Sum.inl ++ a.map Sum.inr

theorem weight_word (b : Fin j → Fin 3) (a : List (Fin 2)) :
    InverseJets.weight (word b a).get = a.length := by
  let l := word b a
  have he : InverseJets.weight l.get = (l.map InverseJets.param).sum := by
    change (∑ i, InverseJets.param (l.get i)) = _
    rw [← Fin.sum_ofFn]
    exact congrArg List.sum ((congrArg (List.map InverseJets.param) (List.ofFn_get l).symm).trans
      List.map_ofFn).symm
  have hl (u : Letters) : ((u.map (Sum.inl : Fin 3 → Letter)).map InverseJets.param).sum = 0 := by
    induction u with
    | nil => rfl
    | cons i u ih => simp only [List.map_cons,List.sum_cons,InverseJets.param,ih,zero_add]
  have hr (u : List (Fin 2)) :
      ((u.map (Sum.inr : Fin 2 → Letter)).map InverseJets.param).sum = u.length := by
    induction u with
    | nil => rfl
    | cons i u ih => simp only [List.map_cons,List.sum_cons,InverseJets.param,ih,List.length_cons,Nat.add_comm]
  exact he.trans (by unfold l word; rw [List.map_append,List.sum_append,hl,hr,zero_add])

def ChartBound (f : Source → ℝ) (x : Ambient) (c : Plane) (j : ℕ) (K : ℝ) : Prop :=
  ∀ n ≤ j+2, ∀ v : Fin n → Letter, InverseJets.weight v ≤ 2 →
    |InverseJets.jet f (x,c) v| ≤ K

theorem ChartBound.word_bound (h : ChartBound f x c j K) (hf : ContDiffOn ℝ ∞ f region)
    (hz : (x,c) ∈ region) (b : Fin j → Fin 3) (a : List (Fin 2)) (ha : a.length ≤ 2) :
    |directional (axes b) (fun y => directional (a.map parameterAxis) f (y,c)) x| ≤ K := by
  have hn : (word b a).length ≤ j+2 := by simp [word,ha]
  have hb := h _ hn (word b a).get ((weight_word b a).trans_le ha)
  have he := Sobolev.directional_eq_iteratedFDeriv open_region
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (word b a).length)) le_rfl
      (InverseJets.direction ∘ (word b a).get) hz
  rw [← List.map_ofFn,List.ofFn_get,word,List.map_append,List.map_map,List.map_map,append] at he
  have hs := slice_word (smooth_word open_region hf (a.map parameterAxis)) hz.2 (List.ofFn b) hz.1
  rw [List.map_ofFn] at hs
  rw [axes,hs]
  exact (congrArg abs he).trans_le hb

end Curvature.Initial.ShellRound
