module
public import Nopert.Rhombicosidodecahedron.Contact.Witness

@[expose] public section
namespace Icosahedral.RID
open Icosahedral.Contact

/-! Each string is a preorder tree. Digits denote split coordinates, characters from a onward
index contacts, and ! denotes a switch of representation. -/

def contacts0 : List Contact := [
  ⟨1,1,0⟩,
  ⟨1,1,3⟩,
  ⟨11,1,0⟩,
  ⟨11,11,3⟩,
  ⟨11,11,4⟩,
  ⟨11,4,3⟩,
  ⟨14,14,3⟩,
  ⟨14,15,1⟩,
  ⟨14,5,3⟩,
  ⟨15,15,1⟩,
  ⟨15,5,3⟩,
  ⟨21,11,3⟩,
  ⟨21,21,2⟩,
  ⟨26,14,3⟩,
  ⟨26,26,2⟩,
  ⟨26,26,4⟩,
  ⟨27,14,3⟩,
  ⟨27,15,1⟩,
  ⟨27,5,3⟩,
  ⟨3,1,3⟩,
  ⟨3,3,2⟩,
  ⟨3,3,4⟩,
  ⟨4,1,0⟩,
  ⟨4,4,3⟩,
  ⟨5,15,1⟩,
  ⟨5,3,2⟩,
  ⟨5,5,1⟩,
  ⟨5,5,3⟩,
  ⟨5,5,4⟩,
  ⟨7,1,0⟩]

def plans0 : List (Nat × Bool × Int × String) := [
  (3,true,-3,"25jr4512k45k2k5kk5k2k5kk25kk452kk2k5kk52kk2k5kk2q1452q5qq2sq52q5qqq452q5qq2qq55qqq5124kk452kk2k5kk5ww25kk455uk2k5k4kx54ww4ww2q52q5qqq"),
  (3,true,-2,"5jr"),
  (3,true,1,"25jr452455ff04e5u4ff2k5k02kkk50u5uk05u44vvv2k5k02kkk455ff04vv245f4ff5f4f5ff45f4ff5f0v4f5ff55uu0v2450uk04vv5kq5u0v5kq45u0v5f4fv5u4vv24504e5ta2s5qq0tq5045tat2q5qq0aq4504tt2450eqd504etq0tq454eed50t4e4eet0t52mmt550t204ttq40t45ttttt2tt52455bu0425uvvw2k05u5kqk45www455bu04vx245u4vv5ux45u4vv5ux54ww4ww245540t2kqxt0aq54xx0aq45544ttxt2tt54xx0a4t2xx"),
  (3,true,2,"451451ff05u4f1fu15f40~~4ff5f440f~f4f1ff5f05u41uuu15f44f5ff5f05u14f4uu4fu05f014f4f4uu4f4uukk45f5f4f5ff5u5f04uu0414fvvvk455uf04vu145f5f1ff5f5f4ff45f4f1ff5f0v5f4ff55uu0v145u5f04uu04fvk5u0v5u40vkv45u0v5u41fvv5u4vv145050v141~4ee51~4vvt44evvt14~501~4~~~m45014~~4ee4~~m505140e~5fm4e4eem014~~54~4eemqm4mm5050t544vvvtt1450514~~401~v~0v55fmtm1~4~501~4~55fmtqmm5051544mm4mvm40t45vtvvt050141~4~54~mt5504mvqta540414~vtvq4tttqtqa4505140v54fft4vt44vttt015041~4~5ft5044vttqtqm50454fvt4ttqtqm5504tt054140tqttttqta4ma45045ttv14504ee14~5ed4e5edm5050v14e4tt4vtt0145ed54eet45et54ettqm454e1eem504tt054ettqt5mm504tt145045ttt054145ftttttqt50t540tqtta540t50tqt4ttt4tt51454uu45u01vu45u104uu0410vkvwk4vvww5ww454uu04v1wv145u4vv5uw45u4vv5ux54ww4ww1450454vxax1544504vt041510vktatxqaxwa5440t50tqaxxaa54xw4aa45041ttx1544ttxt541ttxt1tt54xx0a51ata"),
  (3,false,-3,"224525ohh5h4pd555{{h25h4zzhhi"),
  (3,false,-2,"40p55op4pp515o4}w5o4}o4p5}z"),
  (3,false,1,"2450o25o4oo5{4oo0p24pp20phh5245{o5ow5{4ow25p4zp0p204pphhi"),
  (3,false,2,"i"),
  (4,true,-3,"5w1w5w23w2xx3xx"),
  (4,true,-2,"5w3w1w5wx"),
  (4,true,1,"5w5w23wxx"),
  (4,true,2,"5w3xx"),
  (4,false,-3,"235155c~~235o1~e5o1~e351oo3ho5o3oo1~2351~ed5ed353hpd51~ed5155c~~2353jj1~e5j3jj353jj5f~5jj1~2351~~d51~~d351~~d5rd35151~f~23g5|1~3ie33gg51ff1~5f~13~~23g51~3eed33ii51~3g5~t3nd515f~2351ff1~3ee51ff1~5f~351ff1~5f~51ff1~5f~1~2355~~d51~~1~d351~5~~1~d51~5~~5dd"),
  (4,false,-2,"35135o3oo5o3oo0e35oo5le135pd53pdd53edd51351ff0e1~3ee5j3jj35le5j3ee1353drd5rd35dd5rd"),
  (4,false,1,"230e5235oe5le35{e5fe53eed520e35le5je35fe5fe0e253ded35ed5ed3523g5|e5f3g3ee0e23g5ed33ii53eed525f5ff5f5ff20e35ed5ed353eed53eed"),
  (4,false,2,"3515f3g0f1~3g5u0u~35gg5f0f3g5u1ff135ii53i05et1~50~~t3in33ii50e3g53get3tt515f5f0f1~0f~35f0v5f1ff5f5f1ff135010v~e1~05~t~5dt50513eeet1~05~~~5dd350e1350v~t50e~d53eed3td50e1350e~d50e~d53eed3dd"),
  (5,true,-3,"234am3rr3n41ana"),
  (5,true,-2,"0a34aa4aa"),
  (5,true,1,"234am4ma3n4na"),
  (5,true,2,"3n41ana"),
  (5,false,-3,"23243uu3{uy3jj33||4f2u3u1u|"),
  (5,false,-2,"30l41ul1ll3jj"),
  (5,false,1,"233{{3jj33||4f4bw"),
  (5,false,2,"33||4f3u|")]

def contacts1 : List Contact := [
  ⟨1,4,3⟩,
  ⟨11,11,3⟩,
  ⟨11,21,2⟩,
  ⟨11,21,4⟩,
  ⟨15,1,3⟩,
  ⟨15,2,0⟩,
  ⟨15,2,2⟩,
  ⟨15,2,4⟩,
  ⟨21,21,2⟩,
  ⟨21,33,3⟩,
  ⟨21,33,4⟩,
  ⟨26,14,3⟩,
  ⟨26,14,4⟩,
  ⟨26,5,3⟩,
  ⟨27,5,3⟩,
  ⟨3,1,0⟩,
  ⟨3,1,3⟩,
  ⟨3,1,4⟩,
  ⟨5,1,3⟩,
  ⟨5,2,2⟩,
  ⟨7,11,3⟩,
  ⟨7,11,4⟩,
  ⟨7,4,3⟩,
  ⟨9,1,3⟩]

def plans1 : List (Nat × Bool × Int × String) := [
  (1,true,-3,"2223454xo2345xa5aa45oe5aa345xe5aa45oe5oa53o2oo2345aa5aa54aaj345aa5aa54aaj454x3oo5234ooc34oo4uuc55b23oi34oo4li5234aak34o2ap4jkj3454x2of2345xe5oa45oc5oj5f4ef524o3oo5ff2345aa5aa54o2aaj35f4aa54ffj454x24xof52234oo4uuffc55b234oo4ln4f3fn52354onc3kj4f33fnnj23454xf25f34efc235f4ef5fch524f5ff34f5ff4f5b4ff2345f3aa5fp54f4faj345f5fc53aa2ah54f52fhjc454x2ff54ffc55b24f32fmn4f3mn5234f4fn42fmn342fhm4mnc344h3hh5234f52ff5ff5b4f4f32aam5i4h34f3aa5b4f3an4h2354haj54h3aac54h3a3anj44h55xfh55b234f3ll4hl34h3ll4ll524h3mn54h3nncc223454x5xh4hh55i25i4h33a4fa5b24h3aa34ha4mn35i4h243a4faa34aa44haa5b43hh5b2344f3aaa43nnn3434dad3aa43dnn524h34h3aa5534gancc34h524ha34aa44gaac4h552343hhan343ccn4nnccc454x5xh4h5gg5235b5b4h3ln5l43lll35b5b44g3hl3mn45l3ll5l3ll2534h3nn4mnc35545gg3nncc453mnu5nn3454x5x4xx4h5gc55i235i44g3hh2342aaa432adda343ada3dd5b44g5bg5b233dd3dn34dd3dd35i44g3dd25i34dad3dd5b44h3d3d5bd5b3d3dd52354g2534aa43acac5342aaaccc544gg5234cc4nc3cccc3544gg34cccc545gc3c3cccc454x5x4xx24h5gg34h5gc45ge5ge5235b424h5b34hml34h5b4hm5l4hl25b34mnl345bmm4ml45l34lll5l3ml345i235b4g34hmm5l4hm35b4h2345bgmm345bgm4ll5l45gg3ll53bl235b4mn4mm35b43mmm45lmm453ll2345wll4ll35l4ll4ll53ll234ll4ll34mm4ll235545gg3nncc4534hnn2un53nnn35454g5ggg53nncc45254gnn345gun4nn3uu53nnn23454x5x4xx54ggc55i235b3dd5b43d3d5b4gd3d3dd33d4dd5i3d43d5b4gd4dd52353ccc53c44g3cccc33cc53c44g3ccccc454x5x4xx2354ggg45ge5ge354ggg45ge54gge523453bl235b45gg2345bgm4ml345bgm4mm45l5gg5l3ml35i45gg2345bgm4mm35b4gn4mm45l4g3ll5l34llm53bl235b43mmm5l4mn35b434mmm3mn45l3mm5qm453ll235l43llm5l4ll35l43ll3ll5l43llm53ll2345lmm4mm345lm5qm5l4mn3455wi235i44g5gg235b4gm45lgm35b4gm45lgm45l4g5lg5l34mmm345i4g53blg53bl235b4gm45lgm35b4g3dn45lgm45l4g5lg5l234mm4ll34mm4mm55qq235b4234mmm34mm4mm3mm45l3mm5q3nn35b4234mm4mm345bnm4mm34mdm45l34mmm5q3mm4532lll2345w5lg5l3ml5l43ll3ll345l5lg5l3mm45l3ll5l3mm543llq2345l3mm5qm45lm5lm345l3mm5q3mn45l3mm5l3nn2354254g33nnng54g33nnng2534nnnn345ncn4nnc452345gun4nn345gun45gun3uu553nnnn3452354g4gnc54gnn354g4gnc54g3nnn3cn52345ncn4nn345ncn45nnnc452354gnn45gun354gnn54gnn3uu5253nnn34nn4nn2nn3454x5x4xx254ggg54ggg5235b3dd45b3d5b3d45bgd5b3d5bd35b4dd453bb3d5b3d45bgd5b3d5bd2345dj5d3dj453d54g3ddg3jj53d5dn3jn345dj5d3dd453d54g3ddg5ge53d5dn5nj454x5x4xx2354ggg45ge54gge54g4ggg523455w3bw2345i4g53blg53bl235b4g3dn45l3mm5ln35b43gm3dn45l3mm5lm45l53llg52ll2345lmm4mm345lmm4mm3453bw4g533bllg53bl235b45gg3dn45l3mm5lm35b45gg3dm45l3mm5l3nn453ww534wllg53ll2345lm5ln4mm343mm5ln45lmm55qq23452bb2345bnm4mm345bnm4mm5q253bbn34md4mn453ll234mmm34mm4mm5q34mnm3453bl235b4nn45lnm35b3dn45lnm5q234md4mm35bd4mm453ll234mm4mm34mm4mm5q234mn4mn34mm4mn455w3ww2345l53llg5l234lmm34mm4lm45l5lg5l34llm345l53llg53ll234mm4mm34mm4mm45l53llg52ll234mm4lm34mm4mm543llq2345l34mmm5q3mm45l3mm53ql3mm3453ll234mm4mm34mm4mm5q253mmn34mn4mn453ll234mm4mm34mm4mm53ql234mn4mn34mm4mm3455w3bw23453lw54x33bllg53bl235b45gg3dm45l4gm5l3nn35b44g5gg3d4mn45l34gmm53ll3mn453ww54x3llg53ll2345l3mm5lm45lm5ln345l3mm3mm43mm5lm3453lw54x4x3llg53b2ll23453bb4g35bdm5b3d4mn453ll4g3mm53ll3mm3453bl4g35bdm5b3d4mn453ll4g3mm53ll34mnm453ww54x3llg53ll2345l3mm5l3nn45l3mm3mm345l34gmm53ll3mn45l3mm5l3nn55qq23455qb235b5bn43mm5mn35b5bn43mm3mm5q235bd4mm35bd54mqn453ll2345lnm4mm345ln5mn45ln5mn5q234mm4mm345mnm4mm3455qb235b5bn453ll3nn3mm35b5bn453ll3nn53bmn5q234dd55bbn34dd543bmqn455q3ll2343mm3mm43mm3mm3453lln3mm43mm3mm5q23543llqn54mqn3543mmqn543mmqn455w3ww23453ww53llg53ll2345lmm4mm345lm5ln45lm5ln45l253llg35lg5l4gg53ll234mm4mm345lmm45lnm3453ww54x3llg53ll2343mm5lm45lm5ln345l3mm3mm43mm3mm453ww235l4gg5l4gg345xg5lg45xg3mm53ll2345lm5ln45lm5ln343mm3mm43mm3mm545qqq23453ll234mm4mm345lnm4mm5q234mm4mm34mm4mm453ll234mm4mm34mm45ln5mn54qq234mm4mm34m5qn54mqn3455l3ll2345ln5mn45ln5mn343mm3mm43mm3mm5q2354mqn54mqn3543mmqn543mmqn4525l3ll34ll4ll2345ln3mm43mm3mm343mm3mm43mm53mmn54qq23543llqn43mm5qn343mm5qn453mmn5qn23452354g4gnc45gu53nnu354g4g3nng45gu53nnu5gu52345ncn45nnn3543nnnn45nnn3nn452354gnn54gnn354g3nnn54g3nnn3nn52345nun45nun345nun54nnn3nn3452354g54gngg45gg53nng345gg5534gnngg45gg534nnnn5gu523543nnnn54nnn3543nnnn543nnnn3nn452354g3nnn54g3nnn345gg53nnu45gg53nnn3nn52354nnn54nnn3543nnnn543nn3nnn3nn"),
  (1,true,-1,"0f3453oo345aaa45aaa5o0p34aa4aa453oo534oacc53o4ol534aakj"),
  (1,true,0,"3454x5x4xx54ggg535bd453bb3d5b045bgd3d45bgd5b3d5bd35d3dj453d54gdg4gg50d3d5dn3nn454x5x4xx54g4ggg53454w33llw0345x4x533bllg53bl035b44g3d5mg5bn45l4g3mm5l34mnm35b44g3d5mg5bn45l4g3mm53ll34mnm45w534wllg53lw0345l4gm5l3mn5l43mmm345l34gmm5l3mn45l3mm3mm3453lw54x033bll4x3llg53bl035b44g53bmg3d4mn453ll4g3mm53ll534mnmn3453bl4g53bmg5b3d4mn453ll4g3mm53ll5034lnm34mnmn453ww54x3llg53ll0345l4g3mm5l3mm45l3mm5l3nn345l534gllg53ll3mm45l3mm50ll3mm50q45qqq0345b0345b3dnd435bnm3mm35b5bn453bl3nn3mm5q3d54bqn453ll0345lnm4mm345ln3mm45ln5ln5q0543mlqn345mnm4mm3455bb035b5bn453bl3nn53bln35b43dnn453ll3nn53bmn53bb3d055bbn453bmn5qn455l3ll03453ll0nn3mm43mm3mm3453ll3nn53mln453ll0nn53lln54qq03543mlqn540mmqn3453mmn5qn453mmn5qn450w5w3ww0345w53llg5l0345lmm4mm35l40mmm5l4mn45w53wwg5l034lm4ll345lmm4mm3453ww54x3llg53ll0345l3mm3mm43mm3mm345l3mm5l3nn45l3mm5l3nn453ww053llg345xg5lg45xg5l3gm53ll0343mm5lm45lm5lm345l3mm50ll3nn45l3mm53ll3nm50q45qqq03453ll034mm4mm345lnm4mm5q034mnm34mm4mm45l03mm34mm4mm5q03mm34mm4mm3455l3l0ll0345ln3mm45ln3mm3453ll0nn53lln453ll0nn53lmn54qq03540mmqn540mmqn3453mmn5qn453mmn5qn4503ll34ll4ll0345ln3mm45ln3mm3453ll0nn53m0lmn453ll3nn503ll3m4ll0nn54qq03540lmqn540lmqn3455q3nmn50qqn455q03nn3nnn50qqn34504g54g3nng354g54g3nngg45gg554gngu3nn50534nn4nnn3543nnnn543nnnn3nn4504g54g3nng345gg553nnnu45gg553n0nnnu3nn50534nn4nnn3543nn3nnn540n3nn3nnn3nn"),
  (3,true,-3,"22245du5ik455buu5l5kc2454vvu5l5nc454vv2uu5lm22455l4ww4uu54ll4mn4525l4wl14x5wl4x5wl254uuu544uuuu55l4ll254unu54unu245214x5w4ww4x5w4xl14x5w4xl4x5w4xl21451egu54uuu451ggu54uuu1451egu541eguu451ggu541ggmu52145w4ll5q4ll45w1ll5l4ll145w4l5ql5q5q4mq45w4ll5l4mm21544uunn541nnnn1454uuu54uss454uuu5nu45214x5w4x5wl4x5w4x5wl14x5w4x5w4xl4x5w4x5w4xx21451ege554g4uuuu451gge554xmgu1451ege554g54gmueu451gge5514xggge52145w5l24l4vl141ll4vq4l4ll5q5q1q44mqq45w5l4lm5l25l4mm145lm5q1tm45lm5lm145w25l144ll1q4mq44ll4mm145q4l5q4vv5q1q44mqq45w4l5wm5q25l4mm5l4mm5q5q1q41q45qnqq45w25l144ll4lm44ll4lm145w4lm5w4m5ln45w4ll5w4mm54wq2145l4mm5q4mt45l4mm5l4mm145l24mm145qn5qu4m5qn5q1t45quq45l4mm54qq4m5mu214554uuuu54nss4545nunu54nnu1455244uuu144uut44uunuu51s4tss45541nnnuu554nuuu"),
  (3,true,-1,"4dd"),
  (3,true,0,"4514x5w4x0w5w4xl4x5w4x0x5w4xx1451ege554g0u54gmueu45ge550g14xgggu5145w05w4lm145q4l0v5q4vv5q1q40l4mqq45w4l5wm5q04lm15q4m0mm5l4mm5q5q1q40m1q40m4mqqq45w04l5wm145w4l5wm5w5l4mm45w4l0lm5w5l4mm54wq05l4mm145l04mm145qn5qu45ln5qu5q1t45qut45l04mm145ln5lu4mm54qq04mm145qu5qu54m0qmn145504uu144uut44uunuu50t1s4tss45504uu44nunuu50n54uuuu"),
  (3,false,-3,"222452oo45aaa5o4aa454oo245aaa14ha5f4ea54oo24aa4aa2454oo214ha1h5f4ea14h5aa45fe5f2ah54o4o5qa245aaa14aa45aaa454o2oo2145he5ae4hh54ooc524o51qoa5i4o1aa214aa45aa5aa541aoaj22455b4x4xo524o1oh54x1ogcc55i25i41aoa5i44o1aaa5241a4haa5412aa4haacc455b4x24x5xoi554x214xohccc55b5i214421aadaa424oad2aa4dd5521424aaca424hac2acccc2455bi52ccc55bd5cc4245kddk5dd"),
  (3,false,-1,"0a45o4aa5o1aa"),
  (3,false,0,"4dd"),
  (4,true,-3,"222351ro3aa55ql1p5pp351r3o5qr1p5pp55ql1s52pnp2355q1q1q3o3an1s53aas535qnl21s5nsm355q1q1q5q3am1s53a3ans33mmm22355q1q1q5q3a3mn1s51s32aans55q3ml1s35nsn355q1q1q5q23a5qn33ad3dd1s51s531ssnss55q1q33mlm1s53nns2355q1q1q5q233ab3bd3d3bd1s51s53ctss55q1q1q5q233nnm33nn3nn1s55tss355q1q3d3dd1s55tss55q1q1q5q2331qmm3m1qm31q5q3nn1q5q3nn1s53tts"),
  (4,true,-1,"0a35oa51rop"),
  (4,true,0,"355q1q3d3dd1s5ts55q1q5q1q301q5q3nn1t5q3nn01q5q3nn1t5q30nn3uu5ts"),
  (4,false,-3,"25x5xe5x5xe"),
  (4,false,-1,"5x5xe"),
  (4,false,0,"5x5xe"),
  (5,true,-3,"224ejc2c3j4e2c3jn"),
  (5,true,-1,"4ej"),
  (5,true,0,"3j4e3un"),
  (5,false,-3,"22234xqbbb2i3b4xq"),
  (5,false,-1,"3bb"),
  (5,false,0,"3b4xq")]

def contacts2 : List Contact := [
  ⟨11,11,3⟩,
  ⟨11,21,0⟩,
  ⟨11,21,4⟩,
  ⟨15,1,3⟩,
  ⟨15,2,2⟩,
  ⟨17,11,3⟩,
  ⟨17,21,0⟩,
  ⟨17,21,4⟩,
  ⟨21,29,0⟩,
  ⟨21,33,3⟩,
  ⟨21,33,4⟩,
  ⟨26,14,3⟩,
  ⟨26,14,4⟩,
  ⟨26,5,3⟩,
  ⟨29,29,0⟩,
  ⟨29,33,3⟩,
  ⟨29,33,4⟩,
  ⟨3,1,3⟩,
  ⟨5,1,3⟩,
  ⟨5,2,2⟩,
  ⟨7,11,3⟩,
  ⟨7,11,4⟩,
  ⟨7,4,3⟩,
  ⟨9,1,3⟩]

def plans2 : List (Nat × Bool × Int × String) := [
  (1,true,-3,"23452345x4xx54xx4x5xx45x4xx5x4x5xx345x3ik5w3ai45x4xx5w4x5wx23452354xxj54xxj35cj3jj4dd5233cc45eb5cb34cc5cj53jjd452354xxj45xu5xu354xxj54xxu4dd52345ee54eee54e4eeu345eu5eu54eeu5uu345234cc4ej3cj3jj53c4cc5uu454e3ee3uu554eeuu523453a2aa234aa3aa3a4aa53aa3a4aa455ww235a43aaa45w233aa5w4x3aa5w3a4x3aa5a3a5aa35a4aa5w45w3a4x3aa3a4aa545rrr235aa5a3aa34aa5a4aa3453aw3aa53aa3aa45w235wa5w5l3a44xaa5w3a3a45w4xaa53aw3a5aa2345233cc3c4cc3c4cc235jj5jj35bb5ju5234cc3cc3cc2345bb52bbs54bnn35cj54bbn4523453cc3bb3c5cb45233c4cc45eu52eeu34ec54e2eeu3uu5234cc53cmn3c53cmn3nn33c45cuc454e3c54eeuu53c543accnn54unu52343c5cc3cc453c4mm2nn53c2mc2nn33cc453c5acn53acn55nnn3453cc53buu53cc53ccn45233cc543c4e54eeu3c45cucu3c53c545eucuu5uu53c2453acu5cn3c!5uu452345x4xx5x4x5xx45x4xx53xx4x5x4xx345x4xx5x4x5wx45x4xx53xx4x235x2ffff23452345xu5xu45xd5ed345xu5xu45xd5ed4dd52354e4eeu45eu54eeu354eeu45eu54eeu5uu452345xd5ed45dd5ed345xd5ed45dd5ed4dd52345ed54een45ed55een345ed54een45ed54een4d5uu3454e5ed4dd52354eeu54eeu54eeuu4524e5ed3hh4dd52345ed54eee23hhh3hh5nu523455ww235l45w4e325wm35wmmm5l25l3ml5l34lll5l45l4e3mm5l23mm5l3lm35w5l44e2335wmmm5w5le25l34ll4ll5l34ml4ll5l45l4e23mm3mm5l25l34ll4ll34m3mm5l4m3lm55wl235l5l43a4ll4rr45l5l23m4ll5l3l4ll5r45rrr35l45l3a24ml5l4ll3a245rr!!45w5l234m3ll5l4m2!!45l33ll2!!!2!!455w3ww2345l5l23mm34em4mm5l5l23m4mm34mm4m3mm452ll25l34mm4mm35l4mm5l4m3mm53ll235l4mm5l4m2!!35l43mm2!!2!!345l5l234em4m2mm34e3mm4f2ff5w25l34m3mm43mm23m!!35l5l43mm3m2!!5l423mff2!!453lf235f24f3mff4ff3ff55ww2435l5l3m2!!2!!!2!!55w4wr2345l25l34ll4m2!!35l4m2!!2!!5r22!!!422!!!!3422!!!!!345w5w235w44e25w5le5w5le25l343alm4mm5l343ama43mm3mm45l4e25l3m2mf323mfff5w235l43mm3mm5l43mm23mm43mf!35l43mf23m4m!34f!f4f4f!35w4234x5w5weff25w343a2mfa423mff243mf!3ff33aff4f235wfff245w5w35w3a243m2m!!!22!!!!!455ww2345w234ffff5w235w43ff2!!4f!3ff5f3ff34fff2!!2345234554e3mmuu553mmnu4553mmnu553mmnu35454e5eeu52534mmmn534mm4mmnnu5454e3mmu5253m4nnn34mm4m3mmnu5uu5234553mmnn523mm34mm4mm2nn4523m4mm53m4mmnn5234mm4mm43m5tt!5nu3455234mm4mm34mm4mmnu5235an45tt!35an!n452534mm4m2!!n453m2!!u!u2!!53uuu45234553mmnu5523mm34mm4mmnn4554e3mmnn52534nm4m2!!n354m2!!n2!!2nn34554e3m3mmnu52534mm4m2m!n5354m3nmn543nn2!!nnu4554e253nnn33fffnn5245533nn2!!nn!2!!3un52uuu52345234mm4m5mu34m5mu2!!3uu22!!!422!!!!3422!!!!!55uuu345523544e5eu2534mm4mmn534m3am43nn3mmnu454e23m3mm4e5eeu5234m3mm543nn3m4n!n3543nn3m4n!u5234f4n!ffnu5344e5eu25343mm3am423mmf24m!34n!fu35423mff3a4f!uh234f234h4h!hhhfuuu245535234m2m!43mm!343am!!u22!!!uu!!4523455234e3mfffnu5253543nf2!!n4h!n35huhu452hfn523h!h3uh35huh5uu2!!3452345x3ii54xx3ai45x4xx5x4x5xx345x3ai54xx3aa45xf5xf23453ij2uu53iju544ee4e5euu3453iiu53iiu524f5fufu523452aaa5aa45l5l3a243afaf2!45l5aa!3452aaa5aa45l5ff54lr3a2ff23453a5au2uu2!!54523b53b4f2cfu3b5fuu2!453a5auu!u3455auu53aa3uu5545fu3aouu452345x2ff5x3ff45xf5ff35ff5ff23454ee4dd553ffnu453ff4dd523fff4dn345f4dd5fn5f54dnn523452lf235ffff55l2lf2435f2!ff!35fff452ff2ff53ff23fff354fff5ff235542323hgfff242!33!ff!34fofuu45234fgg3ff5uu5235guq3gf5uu354f3ofu45f3pp52ff3up"),
  (1,true,-1,"345345x4xx54xx4x5xx45x4xx5x4x5xx3450e354xxb54xxj4dd503b4bb354ccb45eb3cc0b53bbd450e354xxj54xxu4dd504e5eu345ee54eee54e4eeu5uu53453aa03aa35aa5a4aa53aa03aa34aa4aa450w5ww0343aaa5w45l3a4x3aa3aa35a43aaa45w033aa5w4x3aa33aa5w4x3aa5a3a5aa55ll03a5aa35aa5a3aa34503bc33cc3c4cc0b35bb5bb503cc33cc3cc0b354bbb54bbb450353ccb544e5ee3c3cmn3453cc3bb3c5cb4504e5ee354ecb45eu5ee3bu503c45mnm34cc53cmn3bn0n53buu5053c43cmmn343c5cb3c5ab453c4mmn53c0mmn0n53nnn45345x4xx5x4x5xx45x4xx53xx4x0x5x4xx3450e354xxu45xd5eu4dd504e5eu354e4eeu54e4eeu5uu450e345xd5ed45dd5ed4dd504e5eu345ed54eeu45ed55een5nu53455ww05w5l344x0m30mml3ll40lml35l45w4e305wm5wmm5l034mll34mlm5l5l44e3ll03ll3mm55wl05l5l34lll35l5l43al3al5l45l0l3ll5l0l3l4lr455ww05w5l0l34ll4ll35l45l03ll3mm5l03ll3m4ll45l5l03ll34mm4mm5l05l3ll35l4mm5l4m3mm50w5w3ww05l0l5l3ll345l5l03ll5l3l4ll5r043llr45r4rrr453wl05l3l4ll35l5l4l0l!45l0m!!5r045r3llr345r0l!!!345055344eem4mmnu34554e3mmuu5530mmmnn4553mmuu553mmnu5uu5050m34mm4mmn34553mmnn503mm3m4mm0nn4503mm3m4mmn503mm34mm4m5mt5nu0n53uuu45050m534mmmnu34553mmnu550m3mmnu4550m3m4emnn503mm34mm54m0mmn0un5uu5050m34mm4mmn34503mm34mm4m5mu3uu503m4mm345mn50ttt04mm!5uu4503m4mm345mu0m!40m!!3uu5034mm54mtu3450m!t!!3uu0u53uuu"),
  (1,true,0,"340f530f45xf53aaff353ifu5fu50f345aa5aa5ff0f3453aau53aau5ou0f453ff5f3ff53ff0o35fu4fo"),
  (3,true,-3,"2452145x4xx51xx214x2!!4x5x4x22!!!14x!4x2!!45x4xx54xx215x4x4x5xx45xx5x4x2mf5f14xff145x2ff52ff24fff45xf5f2ff21454ddd52122!!!454ddd554e2m!nn12!!452hgd2!!5du45214d5dd45dd5ed25h1dhh4dd521454ded554emnn454eed54mmn1245hd5hnh245hd5hnh5nu1452hgd52hg5du45h4dd25h5guh521455ww22!!2!!22!!!455wl2145l5l24m!2!!2!!45l5l4m4mm5l22!!!12!!45ff2!!2!!1455ww25fof2!5wh452ff25fff2!5wf214522!!2!!5uu22!!!452145524m!2!!nu2!!454m5mnn524m!!u12!!4524hhhn2!!5uu2!!14522!!g5uu2!5gp4524hhg5uu2!5gp45251fff1gf215g4dp5g5gn5fp52154fwg5ff1gf215o4pp45gp5gp5fp"),
  (3,true,-1,"45145x4xx51xx5l4x0v4x0m5x4xm45x4xx54xx5l4x0l0m4x5xm1454ddd504dm145du50m4d5muu544dd4mmn4du4504dd14d5dd45dd5ed4dd504mm1544de4mmn544ee0mmn5uu51455ww05wl15l45w0v04vv!4rr5l45l0l4m0l!05wl!54rr40r1r5r0r!r455ww5l0l140m5l4mm5l0l40l!!40m5lm0m5l4m1!m55ww05wl05l5l4l1rl!14550m140m504mm!u51s04ur!u40m50m!u04mm!u4uu504ms145sss05544trruu!4us4504mm1540m4mm0m45mu!u454mmu50m4m1!mu4uu504mm05144mm41ttt4m4m5ttu!4uu"),
  (3,true,0,"5fo"),
  (3,false,-3,"2452145xc5aa45xc5aa4ki2145bb5bb45cj5bb5bj5215a4aa5a4aa5aa5c24j4bcc4552aai5ij55aa5a2jj"),
  (3,false,-1,"455i4ca0j154bbb45bb5bb55a4aa5c4bb"),
  (3,false,0,"454iaj5a5au"),
  (4,true,-3,"2355r1r1rr215ss353cc1ss5215rs35as51rts3c5at1ss15ss35c1ss253c1t!1ss!5215rr5r5rr15rr!215ss35215rs53ttt51rtt1ss23212!!!!!!15ss!355r1r3ar215ss!15ss35au51ttu5215rr5r5rr15rr5r5rr215ss355ttu55tt2uu15ss35pt5ot"),
  (4,true,-1,"355r1r0r5rr15ss353cc0s5ss503cm15ts35ac53aan5ns515rr5r5rr15ss3503mm15ts55ttt5ns501tt15rs55rtt5us"),
  (4,true,0,"30o55r3aa53aou0f53ff3oo"),
  (4,false,-3,"2351xx1d53xdd51xx5dd351xx1d5ed51xx5dd"),
  (4,false,-1,"351xx1d53xdd51xx5dd"),
  (4,false,0,"30f51xx5ed0f51xx3ff"),
  (5,true,-3,"234u24nnu4uu3u4nu"),
  (5,true,-1,"0u34un4uu"),
  (5,true,0,"3un"),
  (5,false,-3,"234w4wr4lw34ll4l2l3lf"),
  (5,false,-1,"0w34w3iw4lw"),
  (5,false,0,"3l4ff")]

def contacts : Chart → List Contact
  | .diagonal => contacts0
  | .lower => contacts1
  | .upper => contacts2

def plans : Chart → List (Nat × Bool × Int × String)
  | .diagonal => plans0
  | .lower => plans1
  | .upper => plans2

def tests (m : Chart) := (contacts m).map fun w => (makeTest m w).map enclose

def root (i : Nat) (positive : Bool) (j : Int) : Box :=
  let full : I := ⟨-unit,unit⟩
  let half : I := ⟨0,unit⟩
  let p : Box := ⟨half,half,full,full,full,full⟩
  let p := if j == -3 then p.set 0 (pt 1)
    else if j == 1 then p.set 1 (pt 1)
    else p.set 2 (pt (if j == -2 || j == -1 then -1 else 1))
  p.set i (pt (if positive then 1 else -1))

end Icosahedral.RID
end
