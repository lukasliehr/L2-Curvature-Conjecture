import Curvature.ProductSlab.Lengths
import Curvature.Recovery.AtomData.Majorant
import Curvature.Recovery.Datum.FaceSections
import Curvature.Recovery.Remainder.Entries
import Curvature.Recovery.Remainder.Interval
import Curvature.Recovery.Remainder.Words

/-!
# Sums of the bounds of the entries

For Lemma `st:fd179-1:atoms`. The first letter of a word of length `j+1` is a derivative of the
entry of a word of length `j`, so `|d^(j+1) B|`, `|d^(j+2) B|`, `|T d^(j+1) B|` and the lengths of
the face derivatives are square sums of the scalar lengths of the entries `φ = (d_W B)_l`. Hence the
energies `𝓔_j`, `S_j` and `P_j` are at most the sums of the scalar energies, mixed norms and budgets
of the entries. The sum of the `48` source norms of one word costs the factor `√48`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_reindex arrayNorm_sq)
open Harmonic (X)
open LapseWords (dW)
open ProductSlab (gradLen hessLen mixedLen secondLen)
open SliceMeasurable (timeMeasure)
open Strategy (Sign)

/-! ### Square sums over the entries -/

section Splitting

/-- The square sum over pairs is the square sum over the second index of the partial lengths. -/
theorem arrayNorm_split {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) :
    arrayNorm P = arrayNorm fun b => arrayNorm fun a => P (a,b) :=
  congrArg Real.sqrt ((Fintype.sum_prod_type_right _).trans
    (Finset.sum_congr rfl fun _ _ => (arrayNorm_sq _).symm))

/-- The first letter of a word of positive length and the remaining word, as an equivalence -/
def wordEquiv (r : ℕ) (κ : Type*) : (Fin (r + 1) → Fin 3) × κ ≃ Fin 3 × (Fin r → Fin 3) × κ where
  toFun := wordHead r
  invFun := wordCons r
  left_inv a := Prod.ext (Fin.cons_self_tail a.1) rfl
  right_inv _ := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*} [Fintype κ] (U : M → κ → ℝ) (j : ℕ)

/-- The entries of `d^(j+1) U` are the derivatives `d_i φ` of the entries `φ` of `d^j U`. The square
sum of any functional of the entries splits accordingly. -/
theorem next_split (F : (M → ℝ) → ℝ) : (arrayNorm fun a => F fun q => jet C (j + 1) U q a) =
    arrayNorm fun a => arrayNorm fun i : Fin 3 => F fun q => C.d (fun z => jet C j U z a) q i := by
  rw [jet_step]
  exact (arrayNorm_reindex (wordEquiv j κ) fun a : Fin 3 × (Fin j → Fin 3) × κ =>
    F fun q => grad C (jet C j U) q a).trans (arrayNorm_split _)

/-- `|d^(j+1) U|` is the square sum of `|dφ|` over the entries of `d^j U`. -/
theorem gradient_split (p : M) : arrayNorm (jet C (j + 1) U p) =
    arrayNorm fun a => gradLen C (fun q => jet C j U q a) p := next_split C U j fun f => f p

/-- `|d^(j+2) U|` is the square sum of `|d²φ|` over the entries of `d^j U`. -/
theorem second_split (p : M) : arrayNorm (jet C (j + 2) U p) =
    arrayNorm fun a => secondLen C (fun q => jet C j U q a) p := by
  refine (gradient_split C U (j + 1) p).trans ((next_split C U j fun f => gradLen C f p).trans ?_)
  refine congrArg arrayNorm (funext fun a => congrArg Real.sqrt ?_)
  exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (ProductSlab.arraySq_nonneg _)

/-- `|T d^(j+1) U|` is the square sum of `|T(dφ)|` over the entries of `d^j U`. -/
theorem mixed_split (p : M) : arrayNorm (time C (jet C (j + 1) U) p) =
    arrayNorm fun a => mixedLen C (fun q => jet C j U q a) p := next_split C U j fun f => C.T f p

variable (Φ : SignedPhases I g t) (σ : Sign) (θ : Angular.Sphere)

/-- The section gradient of `d^(j+1) U` is the square sum of `|∇_P(dφ)|`. -/
theorem section_split (p : M) : Φ.sectionLength σ θ (jet C (j + 1) U) p =
    arrayNorm fun a => Φ.sectionLength σ θ (grad C (single fun q => jet C j U q a)) p := by
  refine (next_split C U j fun f =>
    √(g p (Φ.sectionGradient σ θ f p) (Φ.sectionGradient σ θ f p))).trans ?_
  exact congrArg arrayNorm (funext fun a =>
    (arrayNorm_reindex (Equiv.prodUnique (Fin 3) Unit) _).symm)

/-- The generator derivative of `d^(j+1) U` is the square sum of `|ℓ(dφ)|`. -/
theorem generator_split (p : M) :
    arrayNorm (Φ.alongGenerator σ θ (jet C (j + 1) U) p) = arrayNorm fun a =>
      arrayNorm (Φ.alongGenerator σ θ (grad C (single fun q => jet C j U q a)) p) := by
  refine (next_split C U j fun f => mvfderiv I f p (Φ.generator σ θ p)).trans ?_
  exact congrArg arrayNorm (funext fun a =>
    (arrayNorm_reindex (Equiv.prodUnique (Fin 3) Unit) _).symm)

end Splitting

/-! ### Norms of square sums -/

section Norms

variable {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)] {M κ τ : Type*}
  [Fintype κ] [Fintype τ] [MeasurableSpace M] {ℓ : Leaves J P M} (hℓ : ℓ.Borel) {U : M → κ → ℝ}
  {V : M → τ → ℝ} (h : ∀ p, arrayNorm (U p) = arrayNorm (V p))
  (hV : ∀ b, Measurable fun q => V q b) {p q : ℝ≥0∞}

omit [MeasurableSpace M] in
theorem slice_single (p : ℝ≥0∞) (f : M → ℝ) (s : J) :
    ℓ.slice p (single f) s = eLpNorm (fun x => f (ℓ.map s x)) p (ℓ.measure s) := by
  rw [← eLpNorm_norm fun x => f (ℓ.map s x)]
  exact congrArg (eLpNorm · p (ℓ.measure s)) (funext fun x => single_length f (ℓ.map s x))

theorem single_measurable {f : M → ℝ} (hf : Measurable f) : Measurable (single f) :=
  measurable_pi_iff.mpr fun _ => hf

include hℓ h hV

/-- A slice norm is at most the sum of the norms of the entries. -/
theorem Leaves.slice_split (hp : 1 ≤ p) (s : J) :
    ℓ.slice p U s ≤ ∑ b, ℓ.slice p (single fun q => V q b) s := by
  have hm (b : τ) := ((hV b).comp (hℓ.map s)).aestronglyMeasurable (μ := ℓ.measure s)
  have k := (array_entry_bounds (U := fun x => V (ℓ.map s x)) (p := p) hm).2.1 hp
  simp only [slice_single]
  exact (congrArg (eLpNorm · p (ℓ.measure s)) (funext fun x => h (ℓ.map s x))).trans_le k

/-- A mixed norm is at most the sum of the norms of the entries. -/
theorem Leaves.mixed_split (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ℓ.mixed q p U ≤ ∑ b, ℓ.mixed q p (single fun q => V q b) := by
  have hm (b : τ) : Measurable (ℓ.slice p (single fun q => V q b)) :=
    hℓ.slice (single_measurable (hV b)) p
  refine (eLpNorm_mono_enorm (g := ∑ b, ℓ.slice p (single fun q => V q b)) fun s => ?_).trans
    (eLpNorm_sum_le (fun b _ => (hm b).aestronglyMeasurable) hq)
  rw [Finset.sum_apply]
  exact Leaves.slice_split hℓ h hV hp s

/-- The sum of the slice norms in `L²` over the entries costs the square root of their number. -/
theorem Leaves.slice_entries (s : J) : ∑ b, ℓ.slice 2 (single fun q => V q b) s ≤
    ENNReal.ofReal √(Fintype.card τ) * ℓ.slice 2 U s := by
  have hm (b : τ) := ((hV b).comp (hℓ.map s)).aestronglyMeasurable (μ := ℓ.measure s)
  have k := (array_entry_bounds (U := fun x => V (ℓ.map s x)) (p := 2) hm).2.2.2
  simp only [slice_single]
  refine k.trans_eq (congrArg (_ * ·) ?_)
  exact congrArg (eLpNorm · 2 (ℓ.measure s)) (funext fun x => (h (ℓ.map s x)).symm)

/-- The same for the integrals in time of the slice norms. -/
theorem Leaves.integral_entries : ∑ b, ℓ.mixed 1 2 (single fun q => V q b) ≤
    ENNReal.ofReal √(Fintype.card τ) * ℓ.mixed 1 2 U := by
  have hm (b : τ) : Measurable (ℓ.slice 2 (single fun q => V q b)) :=
    hℓ.slice (single_measurable (hV b)) 2
  simp only [Leaves.mixed,eLpNorm_one_eq_lintegral_enorm,enorm_eq_self]
  rw [← lintegral_finsetSum _ fun b _ => hm b,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun s => Leaves.slice_entries hℓ h hV s

end Norms

/-! ### The norms of an entry -/

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} [MeasurableSpace M]

namespace FramedSlab

variable {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (hJ : Long J) (Φ : FaceFamily I g t) (K : ClosedCut J)

/-- The norms `‖∇_P(dφ)‖ + ‖ℓ(dφ)‖` in `L²(n dt dA_t)` on the face with the label x over the cut -/
def entryFlux (x : Sign × Angular.Sphere × ℝ) (φ : M → ℝ) : ℝ≥0∞ :=
  h.faceFlux hJ Φ K x (grad C (single φ))

/-- The energy `𝓔(φ;I)` of a scalar function, the supremum over the cut of `‖d²φ‖₂ + ‖T(dφ)‖₂` and
the supremum over the faces of the family of the two face norms -/
def entryEnergy (φ : M → ℝ) : ℝ≥0∞ :=
  (⨆ s : K.interval, ((h.over K).slice 2 (single (secondLen C φ)) s +
    (h.over K).slice 2 (single (mixedLen C φ)) s)) + ⨆ x ∈ Φ.labels, h.entryFlux hJ Φ K x φ

omit [MeasurableSpace M] in
/-- The norm `‖∇²φ(s)‖₂ + ‖d(Tφ)(s)‖₂ + ‖dφ(s)‖₂` on the leaf at the time s -/
def entryLeaf (φ : M → ℝ) (s : J) : ℝ≥0∞ :=
  h.leaves.slice 2 (single (hessLen C φ)) s + h.leaves.slice 2 (single (gradLen C (C.T φ))) s +
    h.leaves.slice 2 (single (gradLen C φ)) s

omit [MeasurableSpace M] in
/-- The two norms of the source `□φ` over the cut, `√(b-a) ‖d□φ‖_{L²(dV)}` and
`∫ ‖d□φ(s)‖_{2,s} ds` -/
def entrySources (φ : M → ℝ) : Set ℝ≥0∞ :=
  {ENNReal.ofReal √(K.right - K.left) * (h.over K).bulk (single (gradLen C (C.box φ))),
    (h.over K).mixed 1 2 (single (gradLen C (C.box φ)))}

/-- The bound of `st:a25-short-atoms:wave` for a scalar function over the cut, with the constant c
and the budget b, for both norms of the source -/
def EntryBound (c b : ℝ) (φ : M → ℝ) : Prop := ∀ B ∈ h.entrySources K φ,
  h.entryEnergy hJ Φ K φ + (h.over K).mixed 2 7 (single (gradLen C φ)) + ENNReal.ofReal b ≤
    ENNReal.ofReal c * (h.entryLeaf φ K.start + B)

/-! ### Sums over the entries -/

section Sums

variable [BorelSpace M] [SecondCountableTopology M] {κ : Type*} [Fintype κ] {U : M → κ → ℝ}
  (hU : SmoothArray I U)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] in
include h hJ in
/-- The length of the section gradient of a smooth array is continuous. -/
theorem section_continuous (σ : Sign) (θ : Angular.Sphere) (hU : SmoothArray I U) :
    Continuous (Φ.sectionLength σ θ U) := by
  let n := (Φ.signed (h.temporal hJ) C.clock σ θ).null
  have he : Φ.sectionLength σ θ U = fun p => arrayNorm (screenArray C n U p) := by
    funext p
    rw [← screen_length]
    exact congrArg arrayNorm (funext fun b => by
      rw [Φ.sectionGradient_eq (h.temporal hJ) C.clock])
  rw [he]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ =>
    ((screenArray_smooth C n hU a).mdifferentiable.continuous).pow 2)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] in
include h hJ in
/-- The length of the generator derivative of a smooth array is continuous. -/
theorem generator_continuous (σ : Sign) (θ : Angular.Sphere) (hU : SmoothArray I U) :
    Continuous fun p => arrayNorm (Φ.alongGenerator σ θ U p) := by
  let n := (Φ.signed (h.temporal hJ) C.clock σ θ).null
  have he : Φ.alongGenerator σ θ U = rayArray n U := funext fun p => funext fun b =>
    congrArg (mvfderiv I (fun q => U q b) p) (Φ.fields (h.temporal hJ) C.clock σ θ p).2.symm
  rw [he]
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ =>
    ((rayArray_smooth n hU a).mdifferentiable.continuous).pow 2)

variable (r : ℕ)
include hU

omit [SecondCountableTopology M] in
/-- The face norms of `d^(r+1) U` are at most the sums of those of the entries of `d^r U`. -/
theorem flux_sum (x : Sign × Angular.Sphere × ℝ) : h.faceFlux hJ Φ K x (jet C (r + 1) U) ≤
    ∑ a, h.entryFlux hJ Φ K x fun q => jet C r U q a := by
  have hs (a) : SmoothArray I (grad C (single fun q => jet C r U q a)) :=
    SmoothArray.grad fun _ => (hU.jet r) a
  have k₁ := (array_entry_bounds (μ := h.faceMeasure hJ Φ K x) (p := 2)
    (U := fun p a => Φ.sectionLength x.1 x.2.1 (grad C (single fun q => jet C r U q a)) p) fun a =>
      (h.section_continuous hJ Φ _ _ (hs a)).measurable.aestronglyMeasurable).2.1 one_le_two
  have k₂ := (array_entry_bounds (μ := h.faceMeasure hJ Φ K x) (p := 2)
    (U := fun p a => arrayNorm (Φ.alongGenerator x.1 x.2.1
      (grad C (single fun q => jet C r U q a)) p)) fun a =>
      (h.generator_continuous hJ Φ _ _ (hs a)).measurable.aestronglyMeasurable).2.1 one_le_two
  simp only [entryFlux,faceFlux,Finset.sum_add_distrib]
  rw [funext (section_split C U r Φ.toSignedPhases x.1 x.2.1),
    funext (generator_split C U r Φ.toSignedPhases x.1 x.2.1)]
  exact add_le_add k₁ k₂

variable (B : Cartan.Potential I M)

omit hU in
/-- `𝓔_r ≤ ∑ 𝓔(φ;I)` over the entries `φ` of `d^r B` -/
theorem energy_sum : h.sizeE hJ Φ K B r ≤
    ∑ a, h.entryEnergy hJ Φ K fun q => jet C r (matrices B.B) q a := by
  have hU := potential_smooth B
  have hb := h.borel.cut (K := K.interval) K.subset
  simp only [entryEnergy,Finset.sum_add_distrib]
  refine add_le_add (iSup_le fun s => ?_) (iSup₂_le fun x hx => ?_)
  · have k₁ := Leaves.slice_split hb (second_split C (matrices B.B) r) (fun a =>
      (ProductSlab.secondLen_continuous C ((hU.jet r) a)).measurable) one_le_two s
    have k₂ := Leaves.slice_split hb (mixed_split C (matrices B.B) r) (fun a =>
      (ProductSlab.mixedLen_continuous C ((hU.jet r) a)).measurable) one_le_two s
    refine (add_le_add k₁ k₂).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => le_iSup (fun s : K.interval =>
      (h.over K).slice 2 (single (secondLen C fun q => jet C r (matrices B.B) q a)) s +
        (h.over K).slice 2 (single (mixedLen C fun q => jet C r (matrices B.B) q a)) s) s
  · exact (h.flux_sum hJ Φ K hU r x).trans (Finset.sum_le_sum fun a _ =>
      le_iSup₂ (f := fun x (_ : x ∈ Φ.labels) =>
        h.entryFlux hJ Φ K x fun q => jet C r (matrices B.B) q a) x hx)

omit hU in
/-- `S_r ≤ ∑ ‖dφ‖_{L²L⁷}` over the entries `φ` of `d^r B` -/
theorem endpoint_sum : h.sizeS K B r ≤
    ∑ a, (h.over K).mixed 2 7 (single (gradLen C fun q => jet C r (matrices B.B) q a)) :=
  Leaves.mixed_split (h.borel.cut (K := K.interval) K.subset) (gradient_split C (matrices B.B) r)
    (fun a => (ProductSlab.gradLen_continuous C (((potential_smooth B).jet r) a)).measurable)
    (by norm_num) one_le_two

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] hU in
/-- The entries of `F_W = □(d_W B)` are the functions `□φ` for the entries `φ` of `d_W B`. -/
theorem source_entry (w : Fin r → Fin 3) (b : Fin 3 × Fin 4 × Fin 4) (p : M) :
    gradLen C (C.box fun q => jet C r (matrices B.B) q (w,b)) p =
      arrayNorm fun i => grad C (waveWord C (matrices B.B) (List.ofFn w)) p (i,b) := by
  rw [funext fun q => jet_apply C r q w b]
  rfl

omit hU in
include hJ in
/-- The source norms of the entries of one word cost the factor `√48`. -/
theorem source_sums (w : Fin r → Fin 3) :
    ∑ b, (h.over K).mixed 1 2 (single (gradLen C (C.box fun q => jet C r (matrices B.B) q (w,b)))) ≤
      ENNReal.ofReal √48 *
        (h.over K).mixed 1 2 (grad C (waveWord C (matrices B.B) (List.ofFn w))) ∧
    ∑ b, (h.over K).bulk (single (gradLen C (C.box fun q => jet C r (matrices B.B) q (w,b)))) ≤
      ENNReal.ofReal √48 * (h.over K).bulk (grad C (waveWord C (matrices B.B) (List.ofFn w))) := by
  have hU := potential_smooth B
  have hG : SmoothArray I (grad C (waveWord C (matrices B.B) (List.ofFn w))) :=
    (hU.waveWord (List.ofFn w)).grad
  have hm (b) : Measurable (gradLen C (C.box fun q => jet C r (matrices B.B) q (w,b))) :=
    (ProductSlab.gradLen_continuous C (Atoms.smooth_box C ((hU.jet r) (w,b)))).measurable
  have he (p : M) : arrayNorm (grad C (waveWord C (matrices B.B) (List.ofFn w)) p) =
      arrayNorm fun b => gradLen C (C.box fun q => jet C r (matrices B.B) q (w,b)) p := by
    simp only [source_entry]
    exact arrayNorm_split _
  have hc : ((Fintype.card (Fin 3 × Fin 4 × Fin 4) : ℕ) : ℝ) = 48 := by norm_num
  constructor
  · have k := Leaves.integral_entries (h.borel.cut (K := K.interval) K.subset) he hm
    rwa [hc] at k
  · have k := (array_entry_bounds (p := 2)
      (μ := (h.slabVolume hJ).restrict (t ⁻¹' Icc K.left K.right))
      (U := fun p b => gradLen C (C.box fun q => jet C r (matrices B.B) q (w,b)) p) fun b =>
        (hm b).aestronglyMeasurable).2.2.2
    rw [hc] at k
    rw [h.bulk_over hJ K hG.measurable,funext he]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) k
    rw [h.bulk_over hJ K (single_measurable (hm b)),← eLpNorm_norm fun p =>
      gradLen C (C.box fun q => jet C r (matrices B.B) q (w,b)) p]
    exact congrArg (eLpNorm · 2 _) (funext fun p => single_length _ p)

end Sums

end FramedSlab

end Curvature.Recovery
