import Curvature.Exterior.ScaledPhase.Germs
import Curvature.Optical.NormalizedPhase.Frame
import Curvature.Optical.NormalizedPhase.PrefixFlow

/-!
# The coordinate velocity of the null generator

Second part of Lemma `st:fd119-1:prefix-flow`. The fields b, V and nV are smooth functions of
the lapse, the slice metric and the spatial differential, on the open set of invertible forms
and covectors of positive length. This gives smooth local extensions at both faces.
The bound on nV uses the unit length of V and the lower bound of the metric.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
open scoped RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family Model)
open Parabolic (spatialDeriv)
open Exterior.ScaledPhase (germ_pair)
open Chart (Form Lin)

namespace Symbol

/-- Invertible forms with a covector of positive length. -/
def good : Set (Form Space × Lin Space ℝ) :=
  {z | z.1.IsInvertible} ∩ {z | 0 < z.2 (z.1.inverse z.2)}

theorem invertible_open : IsOpen {z : Form Space × Lin Space ℝ | z.1.IsInvertible} := by
  have h : IsOpen {B : Form Space | B.IsInvertible} :=
    ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := Space) (F := Lin Space ℝ)
  exact h.preimage continuous_fst

theorem raise_smooth : ContDiffOn ℝ ∞ (fun z : Form Space × Lin Space ℝ => z.1.inverse z.2)
    {z | z.1.IsInvertible} := by
  intro z hz
  have h : ContDiffAt ℝ ∞ (fun z : Form Space × Lin Space ℝ => z.1.inverse) z :=
    (show z.1.IsInvertible from hz).contDiffAt_map_inverse.comp z contDiffAt_fst
  exact (h.clm_apply contDiffAt_snd).contDiffWithinAt

theorem good_open : IsOpen good :=
  (contDiffOn_snd.clm_apply raise_smooth).continuousOn.isOpen_inter_preimage invertible_open
    isOpen_Ioi

/-- The dual length of the covector. -/
def len (z : Form Space × Lin Space ℝ) : ℝ := √(z.2 (z.1.inverse z.2))

theorem len_pos {z : Form Space × Lin Space ℝ} (hz : z ∈ good) : 0 < len z := Real.sqrt_pos.mpr hz.2

theorem len_smooth : ContDiffOn ℝ ∞ len good :=
  (contDiffOn_snd.clm_apply (raise_smooth.mono inter_subset_left)).sqrt fun _ hz => hz.2.ne'

end Symbol

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

omit P U in
theorem smooth_postcomp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Event → F} {a : F → G} {D : Set F}
    (hf : Slab.Smooth I f) (ho : IsOpen D) (hD : ∀ z ∈ Slab.side I Space, f z ∈ D)
    (ha : ContDiffOn ℝ ∞ a D) : Slab.Smooth I (fun z => a (f z)) :=
  fun z hz => (hf z hz).postcomp hz ho (hD z hz) ha

omit P U in
theorem smooth_pair {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Event → F} {g : Event → G}
    (hf : Slab.Smooth I f) (hg : Slab.Smooth I g) : Slab.Smooth I (fun z => (f z,g z)) :=
  fun z hz => germ_pair (hf z hz) (hg z hz)

/-- The slice metric and the spatial differential of the phase. -/
def Product.symbol (P : Product τ m I) (U : Family) (θ : Sphere) (p : Event) :
    Form Space × Lin Space ℝ := (P.h p,spatialDeriv (fun q : Event => U (q.1,q.2,θ)) p)

theorem Product.smooth_h_ext (P : Product τ m I) : Slab.Smooth I P.h :=
  smooth_postcomp (f := P.g) (a := form) P.smooth_g isOpen_univ (fun _ _ => mem_univ _)
    contDiff_form.contDiffOn

theorem Product.grad_eq (P : Product τ m I) (U : Family) (θ : Sphere) (p : Event) :
    P.grad U p θ = (P.symbol U θ p).1.inverse (P.symbol U θ p).2 := rfl

/-- The coordinate velocity nV. -/
def Product.velocity (P : Product τ m I) (U : Family) (θ : Sphere) (p : Event) : Space :=
  P.n p • P.V U p θ

namespace Phase

variable (h : Phase P U) (θ : Sphere)
include h

theorem smooth_symbol : Slab.Smooth I (P.symbol U θ) :=
  smooth_pair P.smooth_h_ext fun z hz => (h.smooth_at θ z hz).spatial

omit h in
theorem length_symbol {p : Event} (hp : p ∈ P.slab) :
    P.length p (P.grad U p θ) = Symbol.len (P.symbol U θ p) := by
  rw [Product.length,Product.grad,P.slope_pair hp]
  rfl

theorem symbol_good {p : Event} (hp : p ∈ P.slab) : P.symbol U θ p ∈ Symbol.good := by
  refine ⟨P.h_invertible hp,?_⟩
  have hl := h.length_pos hp θ
  rw [length_symbol θ hp] at hl
  exact Real.sqrt_pos.mp hl

/-- The null lapse has smooth local extensions. -/
theorem smooth_b_ext : Slab.Smooth I (fun p => P.b U p θ) := by
  have hs := smooth_postcomp (h.smooth_symbol θ) Symbol.good_open
    (fun p hp => h.symbol_good θ hp) (Symbol.len_smooth.inv fun z hz => (Symbol.len_pos hz).ne')
  intro z hz
  refine (hs z hz).congr ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact congrArg Inv.inv (length_symbol θ hp).symm

/-- The unit normal has smooth local extensions. -/
theorem smooth_V_ext : Slab.Smooth I (fun p => P.V U p θ) := by
  have hg := smooth_postcomp (h.smooth_symbol θ) Symbol.good_open
    (fun p hp => h.symbol_good θ hp) (Symbol.raise_smooth.mono inter_subset_left)
  exact smooth_postcomp (a := fun z : ℝ × Space => z.1 • z.2) (smooth_pair (h.smooth_b_ext θ) hg)
    isOpen_univ (fun _ _ => mem_univ _) (contDiff_fst.smul contDiff_snd).contDiffOn

theorem smooth_velocity : Slab.Smooth I (P.velocity U θ) :=
  smooth_postcomp (a := fun z : ℝ × Space => z.1 • z.2) (smooth_pair P.smooth_n (h.smooth_V_ext θ))
    isOpen_univ (fun _ _ => mem_univ _) (contDiff_fst.smul contDiff_snd).contDiffOn

variable {p : Event} (hp : p ∈ P.slab)
include hp

omit h θ in
/-- A slice vector of length at most n has Euclidean norm at most `2m^{-1/2}`. -/
theorem norm_le_of_length {v : Space} (hv : P.h p v v ≤ P.n p^2) : ‖v‖ ≤ 2 / √m := by
  have hm := Real.sqrt_pos.mpr P.lower
  have hn := P.lapse _ hp.1 p.2
  rw [le_div_iff₀ hm]
  refine le_of_sq_le_sq ?_ zero_le_two
  rw [mul_pow,Real.sq_sqrt P.lower.le,mul_comm]
  refine ((P.h_lower hp v).trans hv).trans ?_
  exact pow_le_pow_left₀ (P.n_pos hp).le hn.2 2

theorem velocity_bound : ‖P.velocity U θ p‖ ≤ 2 / √m := by
  refine norm_le_of_length hp (le_of_eq ?_)
  rw [Product.velocity,map_smul,map_smul,smul_apply,h.V_unit hp,smul_eq_mul,smul_eq_mul,mul_one,sq]

omit h in
/-- The derivative `∂_t + Y` for Y = nV is nL. -/
theorem generator_velocity : ((1:ℝ),P.velocity U θ p) = P.n p • P.L U p θ := by
  rw [Product.L_eq,Prod.smul_mk,smul_eq_mul,mul_inv_cancel₀ (P.n_pos hp).ne']
  rfl

end Phase

/-- Lemma `st:fd119-1:prefix-flow` for a normalized phase at a fixed angle. The flow
exists for `Y = nV`, whose bound is `K = 2m^{-1/2}`, and derivatives along it are `nL`. -/
theorem Phase.flow (h : Phase P U) (θ : Sphere) :
    (∀ t ∈ I, ∀ x, ‖P.velocity U θ (t,x)‖ ≤ 2 / √m) ∧
    ∃ F G : Event → Space, PrefixFlow I (P.velocity U θ) F G ∧
      ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Event → W},
        ContDiffOn ℝ 1 f P.slab → ∀ t ∈ I, ∀ x,
          HasDerivWithinAt (fun s => f (s,F (s,x)))
            (P.n (t,F (t,x)) • fderivWithin ℝ f P.slab (t,F (t,x)) (P.L U (t,F (t,x)) θ)) I t := by
  have hb : ∀ t ∈ I, ∀ x, ‖P.velocity U θ (t,x)‖ ≤ 2 / √m :=
    fun t ht x => h.velocity_bound θ ⟨ht,mem_univ _⟩
  obtain ⟨F,G,hF⟩ := prefix_flow P.time.1 P.interval (h.smooth_velocity θ)
    (div_nonneg zero_le_two (Real.sqrt_nonneg m)) hb
  refine ⟨hb,F,G,hF,fun hf t ht x => ?_⟩
  have hp : (t,F (t,x)) ∈ P.slab := ⟨ht,mem_univ _⟩
  have ht' := hF.total ht x (hf.differentiableOn one_ne_zero _ hp)
  rwa [Phase.generator_velocity θ hp,map_smul] at ht'

end Curvature.Optical.NormalizedPhase
