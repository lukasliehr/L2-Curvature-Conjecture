import Curvature.Terminal.Collar.Curves
import Curvature.Terminal.Collar.Local

/-!
# Cauchy levels of the product

For `st:fd198-1:attach-collar`, step 3. A curve in the part of `K × N` over a window is mapped
into the given spacetime. Its end conditions are transported in the labels of the normal product,
so it meets the Cauchy levels of the given spacetime. If two windows overlap near an interior
value of time and cover the interval, every full fibre of the product is a Cauchy level.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar

open Causal (Ambient Cauchy Curve Restricted)
open Harmonic (X)
open ShiftedMetric (model)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)

/-- The interval of times translated by `-σ`. -/
def back (A : Time.Domain) (σ : ℝ) : Time.Domain where
  carrier := (fun r => r+σ) ⁻¹' A.carrier
  connected := A.connected.preimage_mono fun _ _ h => add_le_add_left h σ
  proper := by
    obtain ⟨a,ha,b,hb,hab⟩ := A.proper
    exact ⟨a-σ,by rwa [mem_preimage,sub_add_cancel],b-σ,by rwa [mem_preimage,sub_add_cancel],
      sub_lt_sub_right hab σ⟩

theorem back_mem {A : Time.Domain} {σ r : ℝ} (h : r ∈ A.carrier) : r-σ ∈ (back A σ).carrier := by
  change r-σ+σ ∈ A.carrier
  rwa [sub_add_cancel]

theorem back_ends {A : Time.Domain} {σ r : ℝ} (h : r ∈ A.ends) : r-σ ∈ (back A σ).ends := by
  rw [A.ends_iff] at h
  rw [(back A σ).ends_iff]
  rcases h with h|h
  · exact .inl ⟨back_mem h.1,fun x hx => sub_le_iff_le_add.mpr (h.2 hx)⟩
  · exact .inr ⟨back_mem h.1,fun x hx => le_sub_iff_add_le.mpr (h.2 hx)⟩

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] {I : ModelWithCorners ℝ E H}
    {J K : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}

/-- The ambient record of the causal argument for a temporal space with a normal product. -/
theorem ambient [IsManifold I ∞ M] [IsManifold S₃ ∞ N]
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)]
    (h : Temporal.Space I g J t) (P : Temporal.Parametrization I g J t F)
    (hc : ∀ s ∈ J.carrier, Cauchy I g (normal I g t) (I.boundary M) t s) :
    Ambient I g (normal I g t) (I.boundary M) t J := by
  refine ⟨h.slab.clock.continuous,h.slab.values,fun p hp => (h.boundary p).mpr hp,
    fun hc => hc.clock_strict h.slab.metric.toSmoothMetric h.slab.clock h.slab.timelike,?_,hc⟩
  intro p
  obtain ⟨l,he,hl,hr,hv⟩ := P.normal_line p
  exact ⟨l,he,hl,Causal.normal_curve h.slab.timelike hr hv⟩

/-- A limit in the given spacetime comes from a limit in the product. -/
theorem limit_back {ι : Type*} {σ : ℝ} (hP : NormalLapse.Product (V := X) I g J t F)
    {f : Filter ι} {c : ι → K × N} (hc : ∀ u, (c u).1.val-σ ∈ J.carrier) {p : M}
    (hp : t p+σ ∈ K.carrier) (h : Tendsto (fun u => win K F σ (c u)) f (𝓝 p)) :
    ∃ z : K × N, clock K N z = t p+σ ∧ Tendsto c f (𝓝 z) := by
  obtain ⟨⟨s,x⟩,rfl⟩ := hP.onto p
  have hs : t (F (s.val,x)) = s.val := hP.level s.val s.property x
  let c' : ι → J × N := fun u => (⟨(c u).1.val-σ,hc u⟩,(c u).2)
  have h' : Tendsto c' f (𝓝 (s,x)) := hP.embedding.tendsto_nhds_iff.mpr h
  have h₂ : Tendsto (fun u => (c' u).2) f (𝓝 x) := (continuous_snd.tendsto (s,x)).comp h'
  refine ⟨(⟨_,hp⟩,x),rfl,(Prod.tendsto_iff _ _).mpr ⟨tendsto_subtype_rng.mpr ?_,h₂⟩⟩
  have h₁ : Tendsto (fun u => (c' u).1.val+σ) f (𝓝 (s.val+σ)) :=
    (((continuous_subtype_val.comp continuous_fst).tendsto _).comp h').add_const σ
  change Tendsto (fun u => (c u).1.val) f (𝓝 (t (F (s.val,x))+σ))
  rw [hs]
  exact h₁.congr fun u => sub_add_cancel _ _

namespace Window

variable {G : BilinearField model (K × N)} {A : Time.Domain} {σ : ℝ}
    (W : Window G I g J t F A σ)
include W

/-- The end conditions of a curve over a part of the window pass to the given spacetime. -/
theorem restricted {A' D : Time.Domain} (hA : A'.carrier ⊆ A.carrier) {γ : ℝ → K × N}
    (hr : Restricted D A' γ (clock K N)) : Restricted D (back A' σ) (win K F σ ∘ γ) t := by
  have ht (x) (hx : x ∈ D.carrier) : t ((win K F σ ∘ γ) x) = clock K N (γ x)-σ :=
    W.product.level _ (W.shift _ (hA (hr.inside x hx))) _
  have hlim {f : Filter D} {p : M} (hp : t p ∈ (back A' σ).carrier)
      (hl : Tendsto (fun u : D => (win K F σ ∘ γ) u.val) f (𝓝 p)) :
      ∃ z : K × N, clock K N z ∈ A'.carrier ∧ Tendsto (fun u : D => γ u.val) f (𝓝 z) := by
    obtain ⟨z,hz,hl⟩ := limit_back W.product (K := K) (c := fun u : D => γ u.val)
      (fun u => W.shift _ (hA (hr.inside _ u.property))) (W.sub (hA hp)) hl
    exact ⟨z,hz ▸ hp,hl⟩
  refine ⟨fun x hx => ?_,?_,?_⟩
  · rw [ht x hx]
    exact back_mem (hr.inside x hx)
  · rcases hr.lower with ⟨x,hx,he⟩|hn
    · exact .inl ⟨x,hx,by rw [ht x hx.1]; exact back_ends he⟩
    · exact .inr fun ⟨p,hp,hl⟩ => hn (hlim hp hl)
  · rcases hr.upper with ⟨x,hx,he⟩|hn
    · exact .inl ⟨x,hx,by rw [ht x hx.1]; exact back_ends he⟩
    · exact .inr fun ⟨p,hp,hl⟩ => hn (hlim hp hl)

variable [IsManifold S₃ ∞ N] [IsManifold I ∞ M]

/-- A curve which is inextendible over a part of the window reaches all its levels. -/
theorem hits (hG : IsLorentzian model G) (hM : Ambient I g (normal I g t) (I.boundary M) t J)
    {A' D : Time.Domain} (hA : A'.carrier ⊆ A.carrier) {γ : ℝ → K × N}
    (hc : Curve model G (normal model G (clock K N)) D γ)
    (hr : Restricted D A' γ (clock K N)) :
    ∀ r ∈ A'.carrier, ∃ x ∈ D.carrier, clock K N (γ x) = r := by
  intro r hrA
  have hO (x) (hx : x ∈ D.carrier) : γ x ∈ {z : K × N | z.1.val ∈ A.carrier} :=
    hA (hr.inside x hx)
  have hc' : Curve I g (normal I g t) D (win K F σ ∘ γ) := by
    refine curve_map hc hO (fun q hq => (win_smooth W.product (W.near hq)).of_le (by simp))
      (fun q hq u v => ?_) (fun q hq => W.normal_eq hG (⟨q.1.val,hq⟩,q.2))
    rw [W.agrees q hq]
    rfl
  have hb : (back A' σ).carrier ⊆ J.carrier := fun x hx => by
    have h := W.shift _ (hA hx)
    rwa [add_sub_cancel_right] at h
  obtain ⟨u,hu,-⟩ := hM.hit hb hc' (W.restricted hA hr) (back_mem hrA)
  refine ⟨u.val,u.property,?_⟩
  have h := (W.product.level _ (W.shift _ (hO u.val u.property)) _).symm.trans hu
  exact sub_left_injective h

end Window

variable [IsManifold S₃ ∞ N] [IsManifold I ∞ M]
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I' ∞ M'] {J' : Time.Domain} {g' : BilinearField I' M'} {t' : M' → ℝ}
    {F' : ℝ × N → M'} [T2Space N] [SecondCountableTopology N] [Nonempty N]
    {G : BilinearField model (K × N)} {A₁ A₂ : Time.Domain} {σ₁ σ₂ u s : ℝ}

/-- Every full fibre of a product with two overlapping windows is a Cauchy level. -/
theorem cauchy (hG : IsLorentzian model G) (ht : ∀ z, clockSquare model G (clock K N) z < 0)
    (W₁ : Window G I g J t F A₁ σ₁) (W₂ : Window G I' g' J' t' F' A₂ σ₂)
    (h₁ : Ambient I g (normal I g t) (I.boundary M) t J)
    (h₂ : Ambient I' g' (normal I' g' t') (I'.boundary M') t' J')
    (hu : u ∈ K.carrier) (hu' : u ∉ K.ends) (hl : ∀ r ∈ K.carrier, r ≤ u → r ∈ A₁.carrier)
    (hr : ∀ r ∈ K.carrier, u ≤ r → r ∈ A₂.carrier) (hs : s ∈ K.carrier) :
    Cauchy model G (normal model G (clock K N)) (model.boundary (K × N)) (clock K N) s := by
  letI (s : K) : ChartedSpace X (Temporal.Leaf K (clock K N) s) := leafCharts K N s
  letI (s : K) : IsManifold S₃ ∞ (Temporal.Leaf K (clock K N) s) := leafManifold K N s
  have hS := space (N := N) hG ht
  refine Cauchy.of_future fun D γ hc hi => ?_
  have hk : ContMDiff model 𝓘(ℝ,ℝ) 1 (clock K N) := hS.slab.clock
  have hinc := hc.clock_strict hG.toSmoothMetric hk ht
  have hb (z : K × N) (hz : z ∈ model.boundary (K × N)) : clock K N z ∈ K.ends :=
    (hS.boundary z).mp hz
  have hR : Restricted D K γ (clock K N) := by
    refine ⟨fun x _ => (γ x).1.property,?_,?_⟩
    · rcases hi.lower with ⟨x,hx,he⟩|hn
      · exact .inl ⟨x,hx,hb _ he⟩
      · exact .inr fun ⟨p,_,hl⟩ => hn ⟨p,hl⟩
    · rcases hi.upper with ⟨x,hx,he⟩|hn
      · exact .inl ⟨x,hx,hb _ he⟩
      · exact .inr fun ⟨p,_,hl⟩ => hn ⟨p,hl⟩
  have hlow : ∃ r ∈ K.carrier, r < u := by
    by_contra! hn
    exact hu' ((K.ends_iff u).mpr (.inl ⟨hu,hn⟩))
  have hupp : ∃ r ∈ K.carrier, u < r := by
    by_contra! hn
    exact hu' ((K.ends_iff u).mpr (.inr ⟨hu,hn⟩))
  obtain ⟨a,ha,hau⟩ := hlow
  obtain ⟨b,hb',hub⟩ := hupp
  let B₁ : Time.Domain := ⟨⟨K.carrier ∩ Iic u,K.connected.inter ordConnected_Iic⟩,
    a,⟨ha,hau.le⟩,u,⟨hu,mem_Iic.mpr le_rfl⟩,hau⟩
  let B₂ : Time.Domain := ⟨⟨K.carrier ∩ Ici u,K.connected.inter ordConnected_Ici⟩,
    u,⟨hu,mem_Ici.mpr le_rfl⟩,b,⟨hb',hub.le⟩,hub⟩
  obtain ⟨x,hx,he⟩ := hits_of_pieces (A₁ := B₁) (A₂ := B₂) hk.continuous (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) hu hu' hc.continuous hinc hR
    (fun D' hD hR' => W₁.hits hG h₁ (A' := B₁) (fun r h => hl r h.1 h.2) (curve_mono hc hD) hR')
    (fun D' hD hR' => W₂.hits hG h₂ (A' := B₂) (fun r h => hr r h.1 h.2) (curve_mono hc hD) hR')
    s hs
  exact ⟨⟨x,hx⟩,he,fun y hy => Subtype.ext (hinc.injOn y.property hx (hy.trans he.symm))⟩

end Curvature.Terminal.Collar
