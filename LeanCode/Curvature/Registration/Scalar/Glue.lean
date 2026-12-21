import Curvature.Registration.Scalar.Transfer

/-!
# Agreement of the chart solutions on the whole time interval

A label chart is fixed along each flow line. Only the terminal value
and the covector on the terminal leaf are used to compare solutions.
Line uniqueness identifies their geometric linear maps before there
is any assertion about differentiability across different labels.

See `sc:registration:scalar-existence`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    {T : ℝ} {Y₀ Y₁ : N → Target} {A : Target → Target}
    {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {Z : Domain → State} (P : NormalLapse.Product (V := X) I g J t F)

local notation "D" => 𝓘(ℝ,Target)

structure Evolution (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (F : ℝ × N → M) (T : ℝ)
    (Y₀ Y₁ : N → Target) (A : Target → Target)
    (B : Target → Target →L[ℝ] Target →L[ℝ] Target) (χ : OpenPartialHomeomorph N X)
    (Z : Domain → State) : Prop where
  extendsAt : ∀ z ∈ J.carrier ×ˢ χ.target, Coarea.ExtendsAt ∞ (J.carrier ×ˢ χ.target) z Z
  trace : ∀ y ∈ χ.target, Z (T,y) = terminal (chartLapse I g t F χ) T
    (Y₀ ∘ χ.symm) (Y₁ ∘ χ.symm) y
  equation : ∀ y ∈ χ.target, ∀ s ∈ J.carrier, HasDerivWithinAt (fun r => Z (r,y))
    (rhs (chartLapse I g t F χ) (connection I g F J t χ) A B (s,y) (Z (s,y))) J.carrier s
  differential : ∀ y ∈ χ.target,
    fderivWithin ℝ (fun z => (Z z).1) (J.carrier ×ˢ χ.target) (T,y) = (Z (T,y)).2

variable (hJ : J.carrier = Icc 0 T) (hT : 0 < T)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (ha : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C) (hb : ∃ C : ℝ, ∀ x, ‖B x‖ ≤ C)
    (h₀ : ContMDiff S D ∞ Y₀) (h₁ : ContMDiff S D ∞ Y₁)
    (hfix : ∀ x, A (Y₁ x) = Y₁ x)

include P hJ hT hA hB ha hb h₀

include h₁ hfix in
theorem evolution (hχ : χ ∈ maximalAtlas S ∞ N) :
    ∃ Z, Evolution I g J t F T Y₀ Y₁ A B χ Z := by
  have H := coefficients P hχ hJ hT hA hB ha hb
  have hc := contMDiffOn_symm_of_mem_maximalAtlas hχ
  have h₀' : ContDiffOn ℝ ∞ (Y₀ ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.mp (h₀.comp_contMDiffOn hc)
  have h₁' : ContDiffOn ℝ ∞ (Y₁ ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.mp (h₁.comp_contMDiffOn hc)
  obtain ⟨Z,hg,hd⟩ := H.solve h₀' h₁' (fun y _ => hfix _)
  refine ⟨Z,?_,fun y hy => (hd y hy).1,?_,?_⟩
  · rw [hJ]; exact hg
  · rw [hJ]; exact fun y hy => (hd y hy).2.1
  · rw [hJ]; exact fun y hy => (hd y hy).2.2

omit hJ hT hA hB ha hb h₀ in
theorem Evolution.line (hZ : Evolution I g J t F T Y₀ Y₁ A B χ Z)
    (hχ : χ ∈ maximalAtlas S ∞ N) (hx : x ∈ χ.source) {U : Set ℝ}
    (hU : U ⊆ J.carrier) (hs : s ∈ U) (hu : UniqueDiffWithinAt ℝ U s) :
    LineAt P.metric.toSmoothMetric t (fun r => F (r,x))
      (fun r => (Z (r,χ x)).1) (column I g t F χ Z x) A B U s :=
  column_line P hχ hx hU hs hu ((hZ.equation _ (χ.map_source hx) s (hU hs)).mono hU)

omit hJ hT hA hB ha hb h₀ in
theorem linear_ext (hs : s ∈ J.carrier) {L L' : TangentSpace I (F (s,x)) →L[ℝ] Target}
    (hn : L (normal I g t (F (s,x))) = L' (normal I g t (F (s,x))))
    (hd : ∀ v, L (mfderiv S I (fun q => F (s,q)) x v) =
      L' (mfderiv S I (fun q => F (s,q)) x v)) : L = L' := by
  let c := chartAt X x
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨⟨a,w⟩,rfl⟩ := (frame_invertible P hc hs (mem_chart_source X x)).surjective u
  rw [frame_apply,normalVelocity,map_add,map_add,map_smul,map_smul,map_smul,map_smul,hn,hd]

theorem Evolution.agree {κ : OpenPartialHomeomorph N X} {W : Domain → State}
    (hZ : Evolution I g J t F T Y₀ Y₁ A B χ Z)
    (hW : Evolution I g J t F T Y₀ Y₁ A B κ W)
    (hχ : χ ∈ maximalAtlas S ∞ N) (hκ : κ ∈ maximalAtlas S ∞ N)
    (hx : x ∈ χ.source) (hx' : x ∈ κ.source) (hs : s ∈ J.carrier) :
    (Z (s,χ x)).1 = (W (s,κ x)).1 ∧ column I g t F χ Z x s = column I g t F κ W x s := by
  have ht : T ∈ J.carrier := hJ.symm ▸ right_mem_Icc.mpr hT.le
  have h₁ := column_terminal P hχ hx ht h₀ (hZ.trace _ (χ.map_source hx))
  have h₂ := column_terminal P hκ hx' ht h₀ (hW.trace _ (κ.map_source hx'))
  have hi := hJ.ge
  exact line_unique P hJ hT hA hB ha hb hi
    (fun s hs => hZ.line P hχ hx hi hs (uniqueDiffOn_Icc hT s hs))
    (fun s hs => hW.line P hκ hx' hi hs (uniqueDiffOn_Icc hT s hs))
    (right_mem_Icc.mpr hT.le) (h₁.1.trans h₂.1.symm)
    (linear_ext P ht (h₁.2.1.trans h₂.2.1.symm)
      (fun v => (h₁.2.2 v).trans (h₂.2.2 v).symm)) s (hJ.le hs)

omit P hJ hT hA hB ha hb h₀ [IsManifold I ∞ M] [IsManifold S ∞ N] in
theorem Evolution.congr {W : Domain → State} (hZ : Evolution I g J t F T Y₀ Y₁ A B χ Z)
    (ht : T ∈ J.carrier) (he : EqOn W Z (J.carrier ×ˢ χ.target)) :
    Evolution I g J t F T Y₀ Y₁ A B χ W where
  extendsAt z hz := by
    obtain ⟨V,U,ho,hm,hc,he'⟩ := hZ.extendsAt z hz
    exact ⟨V,U,ho,hm,hc,he'.trans (he.symm.mono inter_subset_left)⟩
  trace y hy := (he ⟨ht,hy⟩).trans (hZ.trace y hy)
  equation y hy r hr := by
    rw [he ⟨hr,hy⟩]
    exact (hZ.equation y hy r hr).congr_of_mem (fun _ hs => he ⟨hs,hy⟩) hr
  differential y hy := by
    have hh : (fun z => (W z).1) =ᶠ[𝓝[J.carrier ×ˢ χ.target] (T,y)] fun z => (Z z).1 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact congrArg Prod.fst (he hz)
    rw [hh.fderivWithin_eq (congrArg Prod.fst (he ⟨ht,hy⟩)),he ⟨ht,hy⟩]
    exact hZ.differential _ hy

include h₁ hfix in
theorem glue (R : Temporal.Parametrization I g J t F) :
    ∃ (Y : M → Target) (L : ∀ p : M, TangentSpace I p →L[ℝ] Target),
    ∀ χ ∈ maximalAtlas S ∞ N, Evolution I g J t F T Y₀ Y₁ A B χ (components I g t F χ Y L) := by
  choose! Z hZ using fun χ hχ => evolution P hJ hT hA hB ha hb h₀ h₁ hfix (χ := χ) hχ
  let c := chartAt X (M := N)
  let Y := fun p : M => (Z (c (R.label p)) (t p,c (R.label p) (R.label p))).1
  let L : ∀ p : M, TangentSpace I p →L[ℝ] Target :=
    fun p => column I g t F (c (R.label p)) (Z (c (R.label p))) (R.label p) (t p)
  refine ⟨Y,L,fun χ hχ => (hZ _ hχ).congr (hJ.symm ▸ right_mem_Icc.mpr hT.le) ?_⟩
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  have hc : c x ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas x
  have hh := Evolution.agree P hJ hT hA hB ha hb h₀ (hZ _ hc) (hZ _ hχ) hc hχ
    (mem_chart_source X x) hx hs
  have hlabel : R.label (F (s,x)) = x := R.label_map ⟨s,hs⟩ x
  rw [components_apply hx]
  apply Prod.ext
  · change Y (F (s,x)) = _
    simp only [Y,hlabel,R.level s hs x]
    exact hh.1
  · apply ContinuousLinearMap.ext
    intro w
    change L (F (s,x)) (frame I g t F χ s x w) = _
    unfold L
    erw [hlabel,R.level s hs x,hh.2]
    exact column_frame P hχ hx hs w

end Curvature.Registration.Scalar
