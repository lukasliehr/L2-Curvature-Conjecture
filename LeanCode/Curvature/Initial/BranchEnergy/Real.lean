import Curvature.Initial.BranchEnergy.Complex

/-!
# Real fields and their Sobolev lifts

Only the third integer order of the given paths is used. Values
on the entire closed time interval determine their classical jets
there. The Fourier norms of real fields are computed on their
complex images.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open Sobolev (Hs axis)
open Parabolic.Graph (Plane)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Field)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

abbrev Slice := Plane → ℝ
abbrev Scalar := ℝ → Slice
abbrev Vector := Fin 2 → Scalar
abbrev Matrix := Fin 2 → Vector

def embed (f : Slice) : Field := fun y => f y
def lift (f : Scalar) (t : ℝ) : Field := embed (f t)
def vector (F : Vector) : RowField := fun i => lift (F i)
def matrix (K : Matrix) : MatrixField := fun i => vector (K i)

def spatial (i : Fin 2) (f : Slice) (y : Plane) := fderiv ℝ f y (axis i)

def flux (K : Matrix) (p : Scalar) (i : Fin 2) (t : ℝ) (y : Plane) :=
  ∑ j, K i j t y * spatial j (p t) y

def Smooth (r : ℝ) (f : Scalar) := ∀ t ∈ I r, ContDiff ℝ ∞ (f t)
def TimeJet (r : ℝ) (f q : Scalar) : Prop :=
  ∀ t ∈ I r, ∀ y, HasDerivWithinAt (fun s => f s y) (q t y) (I r) t

def Classical (r : ℝ) (p q g : Scalar) (F : Vector) (K : Matrix) : Prop :=
  ∀ t ∈ I r, ∀ y, q t y - ∑ i, spatial i (spatial i (p t)) y =
    (∑ i, spatial i (flux K p i t + F i t) y) + g t y

variable {r : ℝ} {p q g : Scalar} {F : Vector} {K : Matrix}

def Path.ofC1 (hr : -2 < r) (u : ℝ → Strong) (hu : ContDiffOn ℝ 1 u (I r)) : Path r where
  val := u
  dt := derivWithin u (I r)
  cont := hu.continuousOn
  jet := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hr)).mp hu).2
  has t ht := (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hr)).mp hu).1 t ht).hasDerivWithinAt

theorem smooth_embed {f : Slice} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (embed f) :=
  Complex.ofRealCLM.contDiff.comp h

theorem Smooth.lifted (h : Smooth r p) (t : ℝ) (ht : t ∈ I r) : ContDiff ℝ ∞ (lift p t) :=
  smooth_embed (h t ht)

theorem TimeJet.lifted (h : TimeJet r p q) : Rate (lift p) (lift q) r :=
  fun t ht y => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (h t ht y)

theorem smooth_spatial (i : Fin 2) {f : Slice} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spatial i f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem part_embed (i : Fin 2) {f : Slice} (h : ContDiff ℝ ∞ f) :
    part i (embed f) = embed (spatial i f) := by
  funext y
  exact DFunLike.congr_fun
    (Complex.ofRealCLM.hasFDerivAt.comp y (h.differentiable (by simp) y).hasFDerivAt).fderiv
    (axis i)

theorem flux_smooth (hp : Smooth r p) (hk : ∀ i j, Smooth r (K i j)) (i : Fin 2) :
    Smooth r (flux K p i) := by
  intro t ht
  exact ContDiff.sum (fun j _ => (hk i j t ht).mul (smooth_spatial j (hp t ht)))

theorem flux_lift (hp : Smooth r p) (K : Matrix) (i : Fin 2) {t : ℝ} (ht : t ∈ I r) :
    product (matrix K i) (lift p) t = embed (flux K p i t) := by
  funext y
  simp only [product,matrix,vector,lift,part_embed _ (hp t ht),embed,flux,
    Complex.ofReal_sum,Complex.ofReal_mul]

theorem Classical.lifted (h : Classical r p q g F K) (hp : Smooth r p)
    (hf : ∀ i, Smooth r (F i)) (hk : ∀ i j, Smooth r (K i j)) :
    PDE r (lift p) (lift q) (lift g) (vector F) (matrix K) := by
  intro t ht y
  have he (i) : product (matrix K i) (lift p) t + vector F i t =
      embed (flux K p i t + F i t) := by
    rw [flux_lift hp K i ht]
    funext z
    simp [embed,vector,lift]
  have hh (i) : part i (product (matrix K i) (lift p) t + vector F i t) =
      embed (spatial i (flux K p i t + F i t)) := by
    rw [he]
    exact part_embed i ((flux_smooth hp hk i t ht).add (hf i t ht))
  simp only [hh,lift,
    part_embed _ (hp t ht),fun i => part_embed i (smooth_spatial i (hp t ht)),embed]
  simpa only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_sum] using
    congrArg Complex.ofReal (h t ht y)

structure Lift (P : Path r) (p : Scalar) : Prop where
  smooth : Smooth r p
  represents : ∀ t ∈ I r, Represents (lift p t) (P.val t)

theorem Lift.jet {P : Path r} (h : Lift P p) : Jet P (lift p) :=
  ⟨h.represents,h.smooth.lifted⟩

theorem Lift.of_physical {P : Path r} (hs : Smooth r p)
    (h : ∀ t ∈ I r, ⇑(Hs.physical (by norm_num : (0:ℝ) ≤ 3) (P.val t)) =ᵐ[volume] lift p t) :
    Lift P p := ⟨hs,fun t ht => PlanarMultipliers.represents _ (h t ht)⟩

theorem flux_jet {P : Path r} (hp : Smooth r p) {i : Fin 2} (h : Lift P (flux K p i)) :
    Jet P (product (matrix K i) (lift p)) := by
  refine ⟨fun t ht => ?_,fun t ht => ?_⟩
  · rw [flux_lift hp K i ht]
    exact h.represents t ht
  rw [flux_lift hp K i ht]
  exact smooth_embed (h.smooth t ht)

end Curvature.Initial.BranchEnergy
