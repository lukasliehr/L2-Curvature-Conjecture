import Curvature.Initial.Cap
import Curvature.Initial.AngularChain

/-!
# Spatial and round coordinates for the exterior estimates

Lemma 72.27, `st:fd096-3:outer-integrals`. Extend angular functions
homogeneously of degree zero. Differentiate in constant coordinates
in the product, with the newest direction first. The radial derivative
is zero. Thus in two tangent slots the ordinary second differential
already has the round connection correction.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Angular (Sphere Space planeAt)
open Coercivity (radial radial_smooth radial_unit)
open Sobolev (axis directional)
open CapArea (Frame)

abbrev X := Space
abbrev Pair := X × X
abbrev I := Fin 3
abbrev J := Fin 2
abbrev Dir := I ⊕ J

def horizontal (i : I) : Pair := (axis i,0)
def vertical (v : X) : Pair := (0,v)
def direction {w : Sphere} (b : Frame w) : Dir → Pair
  | .inl i => horizontal i
  | .inr i => vertical (b i).val

def Ω : Set Pair := {z | z.2 ≠ 0}

theorem opened : IsOpen Ω := isOpen_ne_fun continuous_snd continuous_const

theorem mem (x : X) (w : Sphere) : (x,w.val) ∈ Ω := ne_zero_of_mem_unit_sphere w

theorem radial_scale {t : ℝ} (ht : 0 < t) (x : X) : radial (t • x) = radial x := by
  by_cases hx : x = 0
  · rw [hx,smul_zero]
  apply Subtype.ext
  rw [radial,radial,dif_neg (smul_ne_zero ht.ne' hx),dif_neg hx]
  change ‖t • x‖⁻¹ • t • x = ‖x‖⁻¹ • x
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_inv_rev,mul_smul,inv_smul_smul₀ ht.ne']

theorem smooth_radial : ContMDiffOn 𝓘(ℝ,X) (𝓡 2) ∞ radial {0}ᶜ := by
  intro x hx
  have hn : x ≠ 0 := hx
  let t := ‖x‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hn)
  have he : (radial x).val = t • x := by rw [radial,dif_neg hn]
  have hu := radial_smooth (radial x)
  rw [he] at hu
  have hv : ContDiff ℝ ∞ (fun z : X => t • z) := contDiff_id.const_smul _
  refine (hu.comp x (hv.contMDiff x)).contMDiffWithinAt.congr ?_ ?_
  · exact fun y _ => (radial_scale ht y).symm
  exact (radial_scale ht x).symm

def omegaVec (z : Pair) := (radial z.2).val

theorem smooth_omega : ContDiffOn ℝ ∞ omegaVec Ω := by
  have h : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (fun v => (radial v).val) {0}ᶜ :=
    contMDiff_coe_sphere.comp_contMDiffOn smooth_radial
  exact (contMDiffOn_iff_contDiffOn.mp h).comp contDiffOn_snd fun _ hz => hz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def lift (f : X × Sphere → E) (z : Pair) := f (z.1,radial z.2)

theorem smooth_lift {f : X × Sphere → E}
    (hf : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,X) (𝓡 2)) 𝓘(ℝ,E) ∞ f) :
    ContDiffOn ℝ ∞ (lift f) Ω :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
    (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (smooth_radial.comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz)))

theorem radial_zero {f : Sphere → E} {w : Sphere}
    (hf : DifferentiableAt ℝ (f ∘ radial) w.val) :
    fderiv ℝ (f ∘ radial) w.val w.val = 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • w.val) w.val 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const w.val
  have he : (fun t : ℝ => f (radial (t • w.val))) =ᶠ[𝓝 1] fun _ => f w := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht
    have ht' : 0 < t := ht
    have hn : ‖t • w.val‖ = t := by
      rw [norm_smul,Real.norm_of_nonneg ht'.le,norm_eq_of_mem_sphere,mul_one]
    have hs : radial (t • w.val) = w := by
      apply Subtype.ext
      rw [radial,dif_neg (norm_pos_iff.mp (hn.symm ▸ ht'))]
      exact (congrArg (fun r : ℝ => r⁻¹ • t • w.val) hn).trans (inv_smul_smul₀ ht'.ne' _)
    rw [hs]
  exact ((hf.hasFDerivAt.comp_hasDerivAt_of_eq 1 hd (one_smul ℝ _).symm).unique
    ((hasDerivAt_const (1:ℝ) (f w)).congr_of_eventuallyEq he))

theorem angular_two {f : Sphere → E} {w : Sphere}
    (hf : ContDiffAt ℝ ∞ (f ∘ radial) w.val) (v e : planeAt w) :
    directional [v.val,e.val] (f ∘ radial) w.val = AngularChain.H f w v e := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he := DFunLike.congr_fun (Chart.hasFDerivAt_eval hd.hasFDerivAt e.val).fderiv v.val
  rw [AngularChain.H,Coercivity.symbol_apply,map_smul,radial_zero (hf.differentiableAt (by simp)),
    smul_zero,sub_zero]
  exact he

theorem smooth {f : Pair → E} (hf : ContDiffOn ℝ ∞ f Ω) (l : List Pair) :
    ContDiffOn ℝ ∞ (directional l f) Ω := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen opened (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem diff {f : Pair → E} (hf : ContDiffOn ℝ ∞ f Ω) (l : List Pair) {z : Pair} (hz : z ∈ Ω) :
    DifferentiableAt ℝ (directional l f) z :=
  ((smooth hf l).contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)

theorem append (l k : List Pair) (f : Pair → E) :
    directional (l++k) f = directional l (directional k f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,directional,directional,ih]

theorem perm {f : Pair → E} (hf : ContDiffOn ℝ ∞ f Ω)
    {l k : List Pair} (hp : l.Perm k) : EqOn (directional l f) (directional k f) Ω :=
  Sobolev.directional_perm opened
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl l.length)) le_rfl hp

theorem post (T : E →L[ℝ] F) {f : Pair → E} (hf : ContDiffOn ℝ ∞ f Ω) (l : List Pair) :
    EqOn (directional l (T ∘ f)) (T ∘ directional l f) Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    change fderiv ℝ (directional l _) x i = _
    rw [(ih.eventuallyEq_of_mem (opened.mem_nhds hx)).fderiv_eq]
    exact DFunLike.congr_fun (T.hasFDerivAt.comp x (diff hf l hx).hasFDerivAt).fderiv _

theorem sub {f g : Pair → E} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (l : List Pair) :
    EqOn (directional l (fun z => f z - g z)) (fun z => directional l f z - directional l g z) Ω := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    change fderiv ℝ (directional l _) x i = _
    rw [(ih.eventuallyEq_of_mem (opened.mem_nhds hx)).fderiv_eq,
      fderiv_fun_sub (diff hf l hx) (diff hg l hx)]
    rfl

end Curvature.Initial.Cap.Outer
