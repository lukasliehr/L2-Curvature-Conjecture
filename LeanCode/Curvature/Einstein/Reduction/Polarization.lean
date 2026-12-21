import Curvature.Einstein.Reduced.Source
import Curvature.Einstein.Reduction.Operators

/-!
# Bilinear polarization of the reduced source

For `st:fd029-1:reduction-coefficients`, take one half of the vertical
second derivative at the zero jet. It is a smooth family of symmetric
bilinear operators. Differentiating the degree-two homogeneity identity
on each ray identifies its diagonal with the required source.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Reduction

section Polarize

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set V} {q : V → W → Z} {x : V}

def polar (q : V → W → Z) (x : V) : W →L[ℝ] W →L[ℝ] Z :=
  let L := ContinuousLinearMap.inr ℝ V W
  (1/2:ℝ) • (L.precomp Z).comp ((fderiv ℝ (fderiv ℝ (Function.uncurry q)) (x,0)).comp L)

theorem polar_apply (q : V → W → Z) (x : V) (u v : W) :
    polar q x u v =
      (1/2:ℝ) • fderiv ℝ (fderiv ℝ (Function.uncurry q)) (x,0) (0,u) (0,v) := rfl

variable (ho : IsOpen D) (hs : ContDiffOn ℝ ∞ (Function.uncurry q) (D ×ˢ univ))

include ho hs

theorem polar_smooth : ContDiffOn ℝ ∞ (polar q) D := by
  let L := ContinuousLinearMap.inr ℝ V W
  have hw := ho.prod (isOpen_univ (X := W))
  have hd := ((hs.fderiv_of_isOpen hw (m := ∞) (by simp)).fderiv_of_isOpen hw
    (m := ∞) (by simp)).comp
      (contDiffOn_id.prodMk (contDiffOn_const (c := (0:W)))) (fun _ hx => ⟨hx,trivial⟩)
  have hL : ContDiffOn ℝ ∞ (fun _ : V => L) D := contDiffOn_const
  have hP : ContDiffOn ℝ ∞ (fun _ : V => (L.precomp Z : ((V × W) →L[ℝ] Z) →L[ℝ] W →L[ℝ] Z)) D := contDiffOn_const
  exact (hP.clm_comp (hd.clm_comp hL)).const_smul (1/2:ℝ)

theorem polar_symm (hx : x ∈ D) (u v : W) : polar q x u v = polar q x v u := by
  have h := (hs.contDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (x,(0:W)) ∈ D ×ˢ univ from ⟨hx,trivial⟩))).isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact congrArg ((1/2:ℝ) • ·) (h (0,u) (0,v))

theorem polar_diag (hx : x ∈ D) (h : ∀ t u, q x (t • u) = (t^2 : ℝ) • q x u) (u : W) :
    polar q x u u = q x u := by
  let L (t : ℝ) := (x,t • u)
  let F := Function.uncurry q
  have hL (t : ℝ) : HasDerivAt L (0,u) t := by
    simpa only [one_smul] using (hasDerivAt_const t x).prodMk ((hasDerivAt_id' t).smul_const u)
  have hw := ho.prod (isOpen_univ (X := W))
  have he (t : ℝ) : fderiv ℝ F (L t) (0,u) = (2*t) • q x u := by
    have H := ((hs.contDiffAt (hw.mem_nhds (show L t ∈ D ×ˢ univ from
      ⟨hx,trivial⟩))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hL t)
    have H' : HasDerivAt (fun r : ℝ => r^2 • q x u) ((2*t) • q x u) t := by
      simpa using ((hasDerivAt_id' t).pow 2).smul_const (q x u)
    exact H.unique (H'.congr_of_eventuallyEq (.of_forall fun r => h r u))
  have hD := ((hs.fderiv_of_isOpen hw (m := ∞) (by simp)).contDiffAt
    (hw.mem_nhds (show L 0 ∈ D ×ˢ univ from ⟨hx,trivial⟩))).differentiableAt (by simp)
  have H := (hD.hasFDerivAt.comp_hasDerivAt 0 (hL 0)).clm_apply
    (hasDerivAt_const (0:ℝ) ((0:V),u))
  have H' : HasDerivAt (fun r : ℝ => (2*r) • q x u) ((2:ℝ) • q x u) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const (q x u)
  have hH := H.unique (H'.congr_of_eventuallyEq (.of_forall he))
  simp only [map_zero,add_zero,show L 0 = (x,0) by simp [L]] at hH
  rw [polar_apply,hH,smul_smul]
  norm_num

end Polarize

/-- State with only the time row prescribed. -/
def timeRow : E →L[ℝ] State :=
  pack.toContinuousLinearMap.comp (LinearMap.toContinuousLinearMap {
    toFun := fun u => Pi.single 0 u
    map_add' := fun u v => Pi.single_add _ _ _
    map_smul' := fun c u => by rw [RingHom.id_apply,Pi.single_smul] })

theorem row_timeRow (i : Fin 4) (v : E) :
    row i (timeRow v) = if i = 0 then v else 0 := by
  change row i (pack (Pi.single 0 v)) = _
  rw [row_pack,Pi.single_apply]

def source (z : E) (U : State) : E := entryEquiv 4 (reducedSource (decode z) (toJet U))

def quadratic (z : E) (U : State) : State :=
  (A₀ z).inverse (timeRow (-source z U))

def B : E → State →L[ℝ] State →L[ℝ] State := polar quadratic

theorem source_smooth : ContDiffOn ℝ ∞ (Function.uncurry source) (domain ×ˢ univ) := by
  have hz : ContDiffOn ℝ ∞ (fun w : E × State => decode w.1) (domain ×ˢ univ) :=
    (decode.contDiff.comp contDiff_fst).contDiffOn
  have hU : ContDiffOn ℝ ∞ (fun w : E × State => toJet w.2) (domain ×ˢ univ) :=
    (toJet.contDiff.comp contDiff_snd).contDiffOn
  exact (entryEquiv 4).contDiff.comp_contDiffOn
    (reducedSource_smooth hz (fun _ hw => admissible_regular hw.1) (contDiffOn_pi.mp hU))

theorem quadratic_smooth : ContDiffOn ℝ ∞ (Function.uncurry quadratic) (domain ×ˢ univ) := by
  exact (inverse_smooth.comp contDiffOn_fst (fun _ hw => hw.1)).clm_apply
    (timeRow.contDiff.comp_contDiffOn source_smooth.neg)

theorem B_smooth : ContDiffOn ℝ ∞ B domain :=
  polar_smooth domain_open quadratic_smooth

theorem B_symm {z : E} (hz : z ∈ domain) (U V : State) : B z U V = B z V U :=
  polar_symm domain_open quadratic_smooth hz _ _

theorem quadratic_homogeneous (z : E) (t : ℝ) (U : State) :
    quadratic z (t • U) = t^2 • quadratic z U := by
  rw [quadratic,source,map_smul,reducedSource_homogeneous,map_smul,← smul_neg,
    map_smul,map_smul]
  rfl

theorem B_diag {z : E} (hz : z ∈ domain) (U : State) : B z U U = quadratic z U :=
  polar_diag domain_open quadratic_smooth hz (quadratic_homogeneous z) U

theorem A₀_B {z : E} (hz : z ∈ domain) (U : State) :
    A₀ z (B z U U) = timeRow (-source z U) := by
  rw [B_diag hz,quadratic,(invertible hz).self_apply_inverse]

theorem B_formula {z : E} (hz : z ∈ domain) (U V : State) :
    B z U V = (1/2:ℝ) • (quadratic z (U+V) - quadratic z U - quadratic z V) := by
  rw [← B_diag hz,← B_diag hz,← B_diag hz,map_add,map_add (B z),
    _root_.add_apply,_root_.add_apply,B_symm hz V U]
  module

end Curvature.Einstein.Reduction
