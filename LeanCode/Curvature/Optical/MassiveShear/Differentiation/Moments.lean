import Curvature.Optical.MassiveShear.Differentiation.PatchField

/-!
# Arrays with first moments

For `st:a19-massive-shear:differentiation`. An array over a patch is moderate of order `s` when it
is a finite sum of components of weighted chart functions, at the optical coordinates of the point,
with coefficients of order `s`. A spatial derivative preserves the order and an angular derivative
at a fixed position lowers it by one, since the coordinates grow. Weighted functions have a first
moment, so moderate arrays of order `-1` are square integrable on the cuts.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Differentiation (region region_open Weighted dir)
open Heat.Parameter (Time)
open Massive (W₂)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-- The differential in space and angle at a fixed time, along a linear map. -/
def slope {Y F : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : Y →L[ℝ] Space × X) (u : ℝ × Space × X → F) (z : ℝ × Space × X) :
    Y →L[ℝ] F := (fderiv ℝ (fun q => u (z.1,q)) z.2).comp κ

section

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (P : Patch) (V : ℝ)

/-- The parameters and the optical coordinates of a point. -/
def Prepared.place (z : ℝ × Space × X) : (ℝ × X) × X := ((D.phaseA P z,z.2.2),(D.mapA P z).2)

/-- Finite sums of components of weighted functions with coefficients of order `s`. -/
inductive Moderate (s : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ × Space × X → F) → Prop
  | zero : Moderate s fun _ => 0
  | term {A : ℝ × Space × X → F} {w : (ℝ × X) × X → C(Icc 0 S,W₂)} (ℓ : W₂ →L[ℝ] ℝ)
      (hA : Symbol (D.box P.toWindow) s A) (hw : Weighted (region (D.box P.toWindow) V) w) :
      Moderate s fun z => ℓ (w (D.place P z) (projIcc 0 S D.pos.le z.1)) • A z
  | add {f g : ℝ × Space × X → F} : Moderate s f → Moderate s g → Moderate s fun z => f z + g z
  | congr {f g : ℝ × Space × X → F} : Moderate s f → (∀ z ∈ D.patchRegion P V, g z = f z) →
      Moderate s g

variable {D P V} {F G H Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {s s' : ℝ} {f g : ℝ × Space × X → F}

namespace Moderate

theorem mono (hf : Moderate D P V s f) (hs : s' ≤ s) : Moderate D P V s' f := by
  induction hf with
  | zero => exact .zero
  | term ℓ hA hw => exact .term ℓ (hA.mono hs) hw
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | congr _ he h₁ => exact h₁.congr he

theorem sum {ι : Type*} (t : Finset ι) {f : ι → ℝ × Space × X → F}
    (hf : ∀ i ∈ t, Moderate D P V s (f i)) : Moderate D P V s fun z => ∑ i ∈ t, f i z := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Products with symbols. -/
theorem bilinear (Q : G →L[ℝ] F →L[ℝ] H) {a : ℝ × Space × X → G}
    (ha : Symbol (D.box P.toWindow) s' a) (hf : Moderate D P V s f) :
    Moderate D P V (s'+s) fun z => Q (a z) (f z) := by
  induction hf with
  | zero => simpa only [map_zero] using zero
  | term ℓ hA hw =>
    simp only [map_smul]
    exact .term ℓ (ha.bilinear Q hA) hw
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | congr _ he h₁ => exact h₁.congr fun z hz => by rw [he z hz]

theorem post (Q : F →L[ℝ] H) (hf : Moderate D P V s f) : Moderate D P V s fun z => Q (f z) := by
  induction hf with
  | zero => simpa only [map_zero] using zero
  | term ℓ hA hw =>
    simp only [map_smul]
    exact .term ℓ (hA.post Q) hw
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | congr _ he h₁ => exact h₁.congr fun z hz => by rw [he z hz]

theorem sub (hf : Moderate D P V s f) (hg : Moderate D P V s g) :
    Moderate D P V s fun z => f z - g z :=
  (hf.add (hg.post (-.id ℝ F))).congr fun z _ => by
    simp [sub_eq_add_neg]

end Moderate

variable (D P) in
theorem Prepared.place_smooth :
    ContDiffOn ℝ ∞ (D.place P) (D.box P.toWindow).dom :=
  ((D.phaseA_smooth P).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn).prodMk
    (contDiff_snd.comp_contDiffOn (D.exterior.mapA P).smooth)

theorem Prepared.place_mem {z : ℝ × Space × X} (hz : z ∈ D.patchRegion P V) :
    D.place P z ∈ region (D.box P.toWindow) V ×ˢ (univ : Set X) :=
  ⟨⟨hz.2,hz.1.2.2⟩,mem_univ _⟩

/-- The components of a weighted function at the points of the patch. -/
theorem component_deriv {w : (ℝ × X) × X → C(Icc 0 S,W₂)}
    (hw : Weighted (region (D.box P.toWindow) V) w) (ℓ : W₂ →L[ℝ] ℝ) {z : ℝ × Space × X}
    (hz : z ∈ D.patchRegion P V) (τ : Icc 0 S) :
    HasFDerivAt (fun q => ℓ (w (D.place P (z.1,q)) τ))
      ((ℓ.comp (ContinuousMap.evalCLM ℝ τ)).comp ((fderiv ℝ w (D.place P z)).comp
        (fderiv ℝ (fun q => D.place P (z.1,q)) z.2))) z.2 := by
  have hd := D.patchRegion_dom P hz
  have h₁ : HasFDerivAt (fun q => D.place P (z.1,q)) (fderiv ℝ (fun q => D.place P (z.1,q)) z.2)
      z.2 := ((Symbol.at_time (D.place_smooth P) hd.1 z.2.1 hd.2.2).differentiableAt
    (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt w (fderiv ℝ w (D.place P z)) (D.place P z) :=
    ((hw.smooth.contDiffAt (((region_open _ V).prod isOpen_univ).mem_nhds
      (D.place_mem hz))).differentiableAt (by simp)).hasFDerivAt
  exact (ℓ.comp (ContinuousMap.evalCLM ℝ τ)).hasFDerivAt.comp z.2 (h₂.comp z.2 h₁)

namespace Moderate

/-- Moderate arrays are differentiable in space and angle. -/
theorem differentiable (hf : Moderate D P V s f) {z : ℝ × Space × X}
    (hz : z ∈ D.patchRegion P V) : DifferentiableAt ℝ (fun q => f (z.1,q)) z.2 := by
  induction hf with
  | zero => exact differentiableAt_const _
  | term ℓ hA hw =>
    have hd := D.patchRegion_dom P hz
    exact (component_deriv hw ℓ hz (projIcc 0 S D.pos.le z.1)).differentiableAt.fun_smul
      ((Symbol.at_time hA.smooth hd.1 z.2.1 hd.2.2).differentiableAt (by simp))
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | congr _ he h₁ =>
    exact h₁.congr_of_eventuallyEq ((D.patchRegion_sliced P z hz).mono fun q hq => he _ hq)

/-- The differentials of moderate arrays along `κ`. -/
theorem slope {κ : Y →L[ℝ] Space × X}
    (hA : ∀ {A : ℝ × Space × X → F}, Symbol (D.box P.toWindow) s A →
      Symbol (D.box P.toWindow) s' (MassiveShear.slope κ A))
    (hp : Symbol (D.box P.toWindow) (s'-s) (MassiveShear.slope κ (D.place P)))
    (hf : Moderate D P V s f) : Moderate D P V s' (MassiveShear.slope κ f) := by
  induction hf with
  | zero => exact zero.congr fun z _ => by simp [MassiveShear.slope]
  | @term A w ℓ hA' hw =>
    let b := Module.finBasis ℝ ((ℝ × X) × X)
    let c (j : Fin (Module.finrank ℝ ((ℝ × X) × X))) : (ℝ × X) × X →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (b.coord j)
    have h₁ (j) : Symbol (D.box P.toWindow) s' fun z =>
        ((c j).comp (MassiveShear.slope κ (D.place P) z)).smulRight (A z) :=
      ((hp.post (ContinuousLinearMap.compL ℝ Y ((ℝ × X) × X) ℝ (c j))).bilinear
        (ContinuousLinearMap.smulRightL ℝ Y F) hA').cast (by ring)
    refine ((term ℓ (hA hA') hw).add (sum Finset.univ fun j _ =>
      term ℓ (h₁ j) (hw.dir (region_open _ V) (b j)))).congr fun z hz => ?_
    have hd := D.patchRegion_dom P hz
    have h₂ : HasFDerivAt (fun q => A (z.1,q)) (fderiv ℝ (fun q => A (z.1,q)) z.2) z.2 :=
      ((Symbol.at_time hA'.smooth hd.1 z.2.1 hd.2.2).differentiableAt (by simp)).hasFDerivAt
    have h₃ := (component_deriv hw ℓ hz (projIcc 0 S D.pos.le z.1)).fun_smul h₂
    refine (congrArg (fun L => L.comp κ) h₃.fderiv).trans (ContinuousLinearMap.ext fun y => ?_)
    have h₄ (m : (ℝ × X) × X) : ℓ (fderiv ℝ w (D.place P z) m (projIcc 0 S D.pos.le z.1)) =
        ∑ j, c j m * ℓ (dir (b j) w (D.place P z) (projIcc 0 S D.pos.le z.1)) := by
      have h₅ : m = ∑ j, c j m • b j := (b.sum_repr m).symm
      conv_lhs => rw [h₅,map_sum,ContinuousMap.sum_apply,map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul,ContinuousMap.smul_apply,map_smul,smul_eq_mul]
        rfl
    have h₅ := h₄ (MassiveShear.slope κ (D.place P) z y)
    simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply,_root_.sum_apply]
    refine congrArg₂ (· + ·) rfl ?_
    refine (congrArg (· • A z) h₅).trans ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [mul_comm,mul_smul]
  | @add f g h₁ h₂ i₁ i₂ =>
    refine (i₁.add i₂).congr fun z hz => ?_
    refine (congrArg (fun L => L.comp κ) (fderiv_fun_add (h₁.differentiable hz)
      (h₂.differentiable hz))).trans ?_
    rfl
  | congr _ he h₁ =>
    refine h₁.congr fun z hz => ?_
    have h₂ := (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      ((D.patchRegion_sliced P z hz).mono fun q hq => he _ hq))
    exact congrArg (fun L : Space × X →L[ℝ] F => L.comp κ) h₂

/-- A spatial derivative preserves the order. -/
theorem dx (hf : Moderate D P V s f) : Moderate D P V s (sx f) := by
  refine hf.slope (κ := .inl ℝ Space X) (fun hA => hA.dx.mono (by linarith)) ?_
  let L : ℝ × X →L[ℝ] (ℝ × X) × X :=
    ((ContinuousLinearMap.inl ℝ ℝ X).comp (.fst ℝ ℝ X)).prod (.snd ℝ ℝ X)
  rw [sub_self]
  refine ((D.exterior.mapA_zero P).post (ContinuousLinearMap.compL ℝ Space (ℝ × X) _ L)).congr
    fun z hz => ?_
  have h₁ := Symbol.hasFDerivAt_position (D.exterior.mapA P).smooth hz.1 z.2.1 hz.2.2
  have h₂ := Symbol.hasFDerivAt_position (D.place_smooth P) hz.1 z.2.1 hz.2.2
  have h₃ : (fun y => D.place P (z.1,y,z.2.2)) =
      fun y => L (D.mapA P (z.1,y,z.2.2)) + ((0,z.2.2),0) := funext fun y => by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change D.phaseA P _ = (D.mapA P _).1 + 0
      rw [D.mapA_fst,add_zero]
    · exact (zero_add _).symm
    · exact (add_zero _).symm
  rw [h₃] at h₂
  exact h₂.unique ((L.hasFDerivAt.comp z.2.1 h₁).add_const _)

/-- An angular derivative at a fixed position lowers the order by one. -/
theorem dθ (hf : Moderate D P V s f) : Moderate D P V (s-1) (sθ f) := by
  refine hf.slope (κ := .inr ℝ Space X) (fun hA => hA.dθ.mono (by linarith)) ?_
  let L : ℝ × X →L[ℝ] (ℝ × X) × X :=
    ((ContinuousLinearMap.inl ℝ ℝ X).comp (.fst ℝ ℝ X)).prod (.snd ℝ ℝ X)
  let L' : X →L[ℝ] (ℝ × X) × X := (ContinuousLinearMap.inl ℝ (ℝ × X) X).comp (.inr ℝ ℝ X)
  have h₀ : (s-1-s : ℝ) = -1 := by ring
  rw [h₀]
  refine (((D.exterior.map_angle P).post (ContinuousLinearMap.compL ℝ X (ℝ × X) _ L)).add
    ((Symbol.constant L').mono (by norm_num))).congr fun z hz => ?_
  have h₁ := Symbol.hasFDerivAt_angle (D.exterior.mapA P).smooth hz.1 z.2.1 hz.2.2
  have h₂ := Symbol.hasFDerivAt_angle (D.place_smooth P) hz.1 z.2.1 hz.2.2
  have h₃ : (fun ϑ => D.place P (z.1,z.2.1,ϑ)) =
      fun ϑ => L (D.mapA P (z.1,z.2.1,ϑ)) + L' ϑ := funext fun ϑ => by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change D.phaseA P _ = (D.mapA P _).1 + 0
      rw [D.mapA_fst,add_zero]
    · exact (zero_add _).symm
    · exact (add_zero _).symm
  rw [h₃] at h₂
  exact h₂.unique ((L.hasFDerivAt.comp z.2.2 h₁).add L'.hasFDerivAt)

end Moderate

end

end Curvature.Optical.MassiveShear
