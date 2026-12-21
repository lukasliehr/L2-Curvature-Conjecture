import Curvature.Bel.Phase.Basic
import Curvature.Bel.Cuts.Data.Area

/-!
# Ambient and spatial regular levels

Lemma 19.39 (`st:fd021-1:phase`). Keep a common open representative
of the scalar. Its ambient and fixed-time levels are regular on the
same open set. Intersecting with the allowed chart side restores
the original level with its cap.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

variable {R : OpticalChart} (P : Phase R) {p : ChartPoint}

def defining (v : ℝ) (p : ChartPoint) := P.extension p - v

theorem defining_smooth (v : ℝ) : ContDiffOn ℝ ∞ (P.defining v) P.domain :=
  (P.extension_smooth.mono (fun _ hx => hx.1)).sub contDiffOn_const

theorem defining_deriv (v : ℝ) (hp : p ∈ P.domain) :
    fderiv ℝ (P.defining v) p = fderiv ℝ P.extension p := by
  have he := (P.extension_smooth.contDiffAt (R.openW.mem_nhds hp.1)).differentiableAt (by simp)
  exact (he.hasFDerivAt.sub_const v).fderiv

def ambient (v : ℝ) : Cuts.Level 3 ChartPoint where
  euclidean := Einstein.spacetime
  U := P.domain
  W := P.domain
  f := P.defining v
  openW := P.domain_open
  sub := Subset.rfl
  zeros := fun _ h => h.1
  smooth := P.defining_smooth v
  regular p hp _ := by
    intro he
    rw [P.defining_deriv v hp] at he
    apply hp.2
    rw [he,ContinuousLinearMap.zero_comp]

def spatialDomain (t : ℝ) : Set ChartSpace := {x | (t,x) ∈ P.domain}

theorem spatialDomain_open (t : ℝ) : IsOpen (P.spatialDomain t) :=
  P.domain_open.preimage (continuous_const.prodMk continuous_id)

theorem slice_deriv (t v : ℝ) {x : ChartSpace} (hx : x ∈ P.spatialDomain t) :
    fderiv ℝ (fun z => P.defining v (t,z)) x =
      (fderiv ℝ P.extension (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ ChartSpace) := by
  have ht := ((P.defining_smooth v).contDiffAt (P.domain_open.mem_nhds hx)).differentiableAt
    (by simp)
  have he := ht.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  rw [P.defining_deriv v hx] at he
  exact he.fderiv

def spatial (t v : ℝ) : Cuts.Level 2 ChartSpace where
  euclidean := ContinuousLinearEquiv.refl _ _
  U := P.spatialDomain t
  W := P.spatialDomain t
  f := fun x => P.defining v (t,x)
  openW := P.spatialDomain_open t
  sub := Subset.rfl
  zeros := fun _ h => h.1
  smooth := (P.defining_smooth v).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => h)
  regular x hx _ := by rw [P.slice_deriv t v hx]; exact hx.2

theorem level_eq (v : ℝ) : P.level v = (P.ambient v).Z ∩ R.O := by
  ext p
  constructor
  · intro hp
    exact ⟨⟨P.subset hp.1,sub_eq_zero.mpr ((P.extension_eq hp.1).trans hp.2)⟩,hp.1⟩
  · rintro ⟨⟨_,he⟩,hp⟩
    exact ⟨hp,(P.extension_eq hp).symm.trans (sub_eq_zero.mp he)⟩

theorem level_allowed (v : ℝ) : P.level v = (P.ambient v).Z ∩ R.allowed := by
  rw [P.level_eq,R.O_eq]
  ext p
  exact and_congr_right fun h => and_iff_right h.1.1

theorem section_eq (t v : ℝ) :
    P.sectionSet t v =
      (fun x : ChartSpace => (t,x)) '' ((P.spatial t v).Z ∩ R.spatialSlice t) := by
  ext ⟨r,x⟩
  constructor
  · rintro ⟨⟨hp,he⟩,_,hr⟩
    change r = t at hr
    subst r
    exact ⟨x,⟨⟨P.subset hp,sub_eq_zero.mpr ((P.extension_eq hp).trans he)⟩,hp⟩,rfl⟩
  · rintro ⟨y,⟨⟨_,hf⟩,hp⟩,he⟩
    cases he
    exact ⟨⟨hp,(P.extension_eq hp).symm.trans (sub_eq_zero.mp hf)⟩,hp,rfl⟩

/-- The factor 1/b comes from inserting T in the optical differential. -/
def measure (v : ℝ) : Measure ChartPoint :=
  ((P.ambient v).σ.restrict R.O).withDensity fun p => ENNReal.ofReal (R.density p / P.b p)

/-- The spatial regular level in a leaf, measured in ambient coordinates. -/
def area (t v : ℝ) : Measure ChartPoint :=
  (((P.spatial t v).σ.restrict (R.spatialSlice t)).withDensity
    fun x => ENNReal.ofReal (R.density (t,x) / P.b (t,x) / R.n (t,x))).map
      (fun x => (t,x))

end Curvature.Bel.Phase
