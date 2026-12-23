import Curvature.Optical.MassiveShear.Differentiation.Bounded
import Curvature.Optical.MassiveShear.Differentiation.Directions
import Curvature.Optical.MassiveShear.Differentiation.Multiply

/-!
# Families with uniform bounds

For `st:a19-massive-shear:differentiation`. A family is uniform when it depends smoothly on the
parameter as a bounded continuous function. Uniform families are closed under products, and the
product of a uniform coefficient with a represented orbit is a represented orbit.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class axis)

/-- A bounded bilinear map preserves smoothness on a set. -/
theorem smooth_apply {P E F G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G) {a : P → E} {b : P → F}
    {O : Set P} (ha : ContDiffOn ℝ ∞ a O) (hb : ContDiffOn ℝ ∞ b O) :
    ContDiffOn ℝ ∞ (fun p => L (a p) (b p)) O :=
  (L.contDiff.comp_contDiffOn ha).clm_apply hb

section Families

variable {P Z U V V' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {O : Set P}

/-- The pointwise product of bounded continuous functions. -/
def pairing (Z : Type) [TopologicalSpace Z] (β : U →L[ℝ] V →L[ℝ] V') :
    (Z →ᵇ U) →L[ℝ] (Z →ᵇ V) →L[ℝ] (Z →ᵇ V') :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun a b => BoundedContinuousFunction.ofNormedAddCommGroup (fun z => β (a z) (b z))
      ((β.continuous.comp a.continuous).clm_apply b.continuous) (‖β‖ * ‖a‖ * ‖b‖) fun z =>
        β.le_of_opNorm₂_le_of_le le_rfl (a.norm_coe_le_norm z) (b.norm_coe_le_norm z))
    (fun a b c => by ext z; exact (congrArg (· (c z)) (map_add β (a z) (b z))))
    (fun r a c => by ext z; exact (congrArg (· (c z)) (map_smul β r (a z))))
    (fun a b c => by ext z; exact map_add (β (a z)) (b z) (c z))
    (fun r a c => by ext z; exact map_smul (β (a z)) r (c z))) ‖β‖ fun a b =>
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) fun z =>
        β.le_of_opNorm₂_le_of_le le_rfl (a.norm_coe_le_norm z) (b.norm_coe_le_norm z)

theorem pairing_apply (β : U →L[ℝ] V →L[ℝ] V') (a : Z →ᵇ U) (b : Z →ᵇ V) (z : Z) :
    pairing Z β a b z = β (a z) (b z) := rfl

/-- The family is smooth as a map into the bounded continuous functions. -/
def Uniform (O : Set P) (G : P → Z → V) : Prop :=
  ∃ g : P → Z →ᵇ V, ContDiffOn ℝ ∞ g O ∧ ∀ p ∈ O, ∀ z, g p z = G p z

theorem Tame.uniform {G : P → Z → V} (h : Tame O G) (hO : IsOpen O) : Uniform O G :=
  ⟨h.family,h.contDiffOn hO fun _ hp z => h.family_apply hp z,fun _ hp z => h.family_apply hp z⟩

namespace Uniform

variable {G : P → Z → V}

theorem congr (h : Uniform O G) {G' : P → Z → V} (he : ∀ p ∈ O, ∀ z, G' p z = G p z) :
    Uniform O G' := by
  obtain ⟨g,hg,hz⟩ := h
  exact ⟨g,hg,fun p hp z => (hz p hp z).trans (he p hp z).symm⟩

theorem mono (h : Uniform O G) {O' : Set P} (hs : O' ⊆ O) : Uniform O' G := by
  obtain ⟨g,hg,hz⟩ := h
  exact ⟨g,hg.mono hs,fun p hp z => hz p (hs hp) z⟩

theorem value (h : Uniform O G) {p : P} (hp : p ∈ O) : Continuous (G p) := by
  obtain ⟨g,-,hz⟩ := h
  exact (g p).continuous.congr (hz p hp)

theorem bound (h : Uniform O G) {p : P} (hp : p ∈ O) : ∃ C : ℝ, ∀ z, ‖G p z‖ ≤ C := by
  obtain ⟨g,-,hz⟩ := h
  exact ⟨‖g p‖,fun z => (congrArg norm (hz p hp z)).symm.trans_le ((g p).norm_coe_le_norm z)⟩

theorem const (c : V) : Uniform O fun (_ : P) (_ : Z) => c :=
  ⟨fun _ => BoundedContinuousFunction.const Z c,contDiffOn_const,fun _ _ _ => rfl⟩

theorem add (h : Uniform O G) {G' : P → Z → V} (h' : Uniform O G') :
    Uniform O fun p z => G p z + G' p z := by
  obtain ⟨g,hg,hz⟩ := h
  obtain ⟨g',hg',hz'⟩ := h'
  exact ⟨fun p => g p + g' p,hg.add hg',fun p hp z => congrArg₂ (· + ·) (hz p hp z) (hz' p hp z)⟩

theorem sum {ι : Type*} (s : Finset ι) {G : ι → P → Z → V} (h : ∀ i, Uniform O (G i)) :
    Uniform O fun p z => ∑ i ∈ s, G i p z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (O := O) (Z := Z) (0 : V)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem bilinear (β : U →L[ℝ] V →L[ℝ] V') {A : P → Z → U} (hA : Uniform O A) (h : Uniform O G) :
    Uniform O fun p z => β (A p z) (G p z) := by
  obtain ⟨a,ha,haz⟩ := hA
  obtain ⟨g,hg,hz⟩ := h
  refine ⟨fun p => pairing Z β (a p) (g p),smooth_apply (pairing Z β) ha hg,fun p hp z => ?_⟩
  rw [pairing_apply,haz p hp,hz p hp]

theorem post (L : V →L[ℝ] V') (h : Uniform O G) : Uniform O fun p z => L (G p z) := by
  obtain ⟨g,hg,hz⟩ := h
  exact ⟨fun p => L.compLeftContinuousBounded Z (g p),
    (L.compLeftContinuousBounded Z).contDiff.comp_contDiffOn hg,
    fun p hp z => congrArg L (hz p hp z)⟩

end Uniform

end Families

variable {J Q W W' U₀ : Type} [TopologicalSpace J] [FirstCountableTopology J] [CompactSpace J]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']
    [NormedAddCommGroup U₀] [NormedSpace ℝ U₀] {O : Set Q}

omit [FirstCountableTopology J] [CompleteSpace W] in
theorem Represents.add {U V : Q × X → C(J,L2Class 2 W)} {F G : Q × X → C(J,W)}
    (h : Represents O U F) (h' : Represents O V G) :
    Represents O (fun p => U p + V p) fun p => F p + G p where
  orbit := ⟨h.orbit.smooth.add h'.orbit.smooth,fun q hq a t => by
    rw [ContinuousMap.add_apply,ContinuousMap.add_apply,map_add,h.orbit.action q hq,
      h'.orbit.action q hq]⟩
  smooth := h.smooth.add h'.smooth
  ae q hq t := by
    filter_upwards [Lp.coeFn_add (U (q,0) t) (V (q,0) t),h.ae q hq t,h'.ae q hq t]
      with y h₁ h₂ h₃
    rw [ContinuousMap.add_apply,h₁,Pi.add_apply,h₂,h₃]
    rfl
  bounded q hq := by
    obtain ⟨C,hC⟩ := h.bounded q hq
    obtain ⟨C',hC'⟩ := h'.bounded q hq
    exact ⟨C+C',fun t y => (norm_add_le _ _).trans (add_le_add (hC t y) (hC' t y))⟩

omit [CompleteSpace W] in
/-- The product of a uniform coefficient with a represented orbit. -/
theorem Represents.mul {V : Q × X → C(J,L2Class 2 W)} {F : Q × X → C(J,W)}
    (h : Represents O V F) (hO : IsOpen O) (β : U₀ →L[ℝ] W →L[ℝ] W') {b : J → Q × X → U₀}
    (hb : Uniform (O ×ˢ univ) fun (p : Q × X) (z : J × X) => b z.1 (p.1,z.2+p.2)) :
    ∃ (V' : Q × X → C(J,L2Class 2 W')) (F' : Q × X → C(J,W')), Represents O V' F' ∧
      ∀ q ∈ O, ∀ y t, F' (q,y) t = β (b t (q,y)) (F (q,y) t) := by
  obtain ⟨g,hg,hz⟩ := hb
  let V' (p : Q × X) : C(J,L2Class 2 W') := multiply J β (g p) (V p)
  have hs : ContDiffOn ℝ ∞ V' (O ×ˢ univ) := smooth_apply (multiply J β) hg h.orbit.smooth
  have ha (q : Q) (hq : q ∈ O) (a : X) (t : J) : ⇑(V' (q,a) t) =ᵐ[volume]
      fun y => β (b t (q,y+a)) (F (q,y+a) t) := by
    filter_upwards [times_ae β (slice U₀ t (g (q,a))) (V (q,a) t),h.ae_shift hq a t] with y h₁ h₂
    change (multiply J β (g (q,a)) (V (q,a)) t) y = _
    rw [multiply_apply,h₁,h₂,slice_apply,hz (q,a) ⟨hq,mem_univ _⟩]
  have hV : Orbit O V' := by
    refine ⟨hs,fun q hq a t => Lp.ext ((ha q hq a t).trans (EventuallyEq.symm ?_))⟩
    exact (translate_of (ha q hq 0 t) a).trans (.of_forall fun y => by simp only [add_zero])
  have hF := Represents.exists_of hV hO
  refine ⟨V',valuePath V',hF,fun q hq y t => ?_⟩
  have h₁ : Continuous fun y => β (b t (q,y)) (F (q,y) t) := by
    refine (β.continuous.comp ?_).clm_apply (h.slice_continuous hO hq t)
    have h₂ : Continuous fun y : X => g (q,0) (t,y) := (g (q,0)).continuous.comp (by fun_prop)
    exact h₂.congr fun y => (hz (q,0) ⟨hq,mem_univ _⟩ (t,y)).trans (by simp only [add_zero])
  refine congrFun ((Continuous.ae_eq_iff_eq volume (hF.slice_continuous hO hq t) h₁).mp
    ((hF.ae q hq t).symm.trans ((ha q hq 0 t).trans (.of_forall fun y => ?_)))) y
  simp only [add_zero]

end Curvature.Optical.MassiveShear.Differentiation
