import Curvature.Einstein.State.Uniform
import Curvature.Einstein.EndWaves.Transfer.Slices

/-!
# Reading ordered coordinate derivatives on a closed time interval

Lemma 27.55 (`st:fd029-6:ordered-jets`). The time letters act on the
pointwise representative of the corresponding Sobolev derivative.
Successive within-derivatives agree with the ambient ones even at the
two faces. The innermost derivative is read from the state.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled.Ordered

open Sobolev (axis directional MultiIndex)
open Weighted (degree)
open Iteration (Domain Curve timeJet jets)
open Reduction (State E)

abbrev Word (i : ℕ) := Fin i → Fin 4

abbrev Array (i : ℕ) := PiLp 2 (fun _ : Word i => E)

def array (i : ℕ) (g : X → Sym 4) (t : ℝ) (x : Domain) : Array i :=
  WithLp.toLp 2 fun w => entryEquiv 4 (directional ((List.ofFn w).map axis) g (point t x))

open EndWaves.Transfer (slice slice_space slice_time)

variable {a t : ℝ} {Ω : Set X} {g : X → Sym 4} {U : Iteration.Field State} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : X → V}

theorem word_smooth (ho : IsOpen Ω) (hZ : ContDiffOn ℝ ∞ Z Ω) (l : List (Fin 4)) :
    ContDiffOn ℝ ∞ (directional (l.map axis) Z) Ω := by
  induction l with
  | nil => exact hZ
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiffOn_const

theorem decode_word (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (l : List (Fin 4)) (j : Fin 4) {p : X} (hp : p ∈ Ω) :
    Reduction.decode (Reduction.row j (directional (l.map axis) (StateEquation.state g) p)) =
      directional ((l ++ [j]).map axis) g p := by
  induction l generalizing p with
  | nil =>
    exact congrFun (StateEquation.state_jet g p) j
  | cons i l ih =>
    let L := Reduction.decode.toContinuousLinearMap.comp (Reduction.row j)
    let f := directional (l.map axis) (StateEquation.state g)
    have hd : DifferentiableAt ℝ f p :=
      ((word_smooth ho (StateEquation.state_smooth ho hg) l).contDiffAt
        (ho.mem_nhds hp)).differentiableAt (by simp)
    have he : directional ((l ++ [j]).map axis) g =ᶠ[𝓝 p] L ∘ f :=
      (ho.eventually_mem hp).mono fun _ hy => (ih hy).symm
    change L (fderiv ℝ f p (axis i)) =
      fderiv ℝ (directional ((l ++ [j]).map axis) g) p (axis i)
    rw [he.fderiv_eq,(L.hasFDerivAt.comp p hd.hasFDerivAt).fderiv]
    rfl

local notation "I" => Icc (-a) a

theorem classify (ha : 0 < a) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hΩ : ∀ t ∈ I, ∀ x, point t x ∈ Ω)
    (he : ∀ t ∈ I, ∀ x, StateEquation.state g (point t x) = U t x)
    (hu : Curve I ⊤ U) (l : List (Fin 4)) :
    ∃ (k : ℕ) (β : MultiIndex 3), k + degree β = l.length ∧ ∀ t ∈ I,
      slice (directional (l.map axis) (StateEquation.state g)) t =
        jets β (timeJet a k U) t := by
  induction l with
  | nil =>
    refine ⟨0,0,by simp [degree],fun t ht => ?_⟩
    rw [jets,Mixed.derivs_zero]
    funext x
    simp only [timeJet,iteratedDerivWithin_zero]
    exact he t ht x
  | cons i l ih =>
    obtain ⟨k,β,hk,hw⟩ := ih
    let f := directional (l.map axis) (StateEquation.state g)
    have hd (t) (ht : t ∈ I) (x) : DifferentiableAt ℝ f (point t x) :=
      ((word_smooth ho (StateEquation.state_smooth ho hg) l).contDiffAt
        (ho.mem_nhds (hΩ t ht x))).differentiableAt (by simp)
    cases i using Fin.cases with
    | zero =>
      refine ⟨k+1,β,by rw [List.length_cons]; omega,fun t ht => ?_⟩
      funext x
      have hh := (slice_time (hd t ht x)).hasDerivWithinAt (s := I)
      have hd' : HasDerivWithinAt (iteratedDerivWithin k (fun s => jets β U s x) I)
          (fderiv ℝ f (point t x) (axis 0)) I t := by
        refine hh.congr_of_mem (fun s hs => ?_) ht
        exact (hu.jets_timeJet ha k β hs x).symm.trans (congrFun (hw s hs).symm x)
      rw [hu.jets_timeJet ha (k+1) β ht,iteratedDerivWithin_succ]
      exact (hd'.derivWithin (uniqueDiffOn_Icc (show -a < a by linarith) t ht)).symm
    | succ i =>
      refine ⟨k,β + Mixed.unitIndex i,by rw [List.length_cons,Weighted.degree_step]; omega,
        fun t ht => ?_⟩
      funext x
      change fderiv ℝ (directional (l.map axis) (StateEquation.state g)) (point t x)
        (axis i.succ) = _
      rw [slice_space (hd t ht x),hw t ht,jets,jets,Mixed.derivs_step axis
        ((hu.timeJet_curve ha k).smooth ht).contDiffOn isOpen_univ β i (mem_univ x)]

/-- Every word identifies a time count and a spatial multiplicity,
with no dependence on the time or the spatial point. -/
theorem component (ha : 0 < a) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hΩ : ∀ t ∈ I, ∀ x, point t x ∈ Ω)
    (he : ∀ t ∈ I, ∀ x, StateEquation.state g (point t x) = U t x)
    (hu : Curve I ⊤ U) {i : ℕ} (hi : 1 ≤ i) (w : Word i) :
    ∃ (k : ℕ) (β : MultiIndex 3) (j : Fin 4), k + degree β + 1 = i ∧
      ∀ t ∈ I, ∀ x, array i g t x w = Reduction.row j (jets β (timeJet a k U) t x) := by
  have h : ∃ l j, List.ofFn w = l ++ [j] := by
    have hl := List.length_ofFn (f := w)
    generalize List.ofFn w = l at hl ⊢
    induction l using List.reverseRecOn with
    | nil => simp at hl; omega
    | append_singleton => exact ⟨_,_,rfl⟩
  obtain ⟨l,j,hl⟩ := h
  obtain ⟨k,β,hk,hw⟩ := classify ha ho hg hΩ he hu l
  refine ⟨k,β,j,?_,fun t ht x => ?_⟩
  · have hn := List.length_ofFn (f := w)
    rw [hl,List.length_append,List.length_singleton] at hn
    omega
  apply Reduction.decode.injective
  change Reduction.decode (entryEquiv 4 (directional ((List.ofFn w).map axis) g (point t x))) = _
  rw [← hw t ht,hl]
  exact ((entryEquiv 4).symm_apply_apply _).trans (decode_word ho hg l j (hΩ t ht x)).symm

end Curvature.Einstein.Filled.Ordered
